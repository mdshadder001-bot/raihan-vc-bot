#!/usr/bin/env python3
"""
Telegram Live Joiner Bot — v6.3 (fixed)
v6.2 থেকে fix: multi-owner crash, hardcoded secret সরানো, export owner+private,
Firebase false-success/key-delete, duplicate-join race, watchdog, SIGTERM shutdown,
health info-leak, import/link validation, OTP/2FA delete, background join.
চালাতে: BOT_TOKEN ও API_HASH বসান (file-এর উপরে অথবা env var), তারপর
  pip install -r requirements.txt && python bot.py
"""
import os
import re
import signal
import copy
import gc
import html
import base64
import ctypes
import inspect
import asyncio
import hashlib
import io
import json
import logging
import random
import threading
import time
import traceback
from datetime import datetime
from urllib.parse import urlparse, quote
from aiohttp import web, ClientError, ClientSession, ClientTimeout

# ─── EARLY OS-LEVEL RAM OPTIMIZATION (MUST RUN BEFORE THREADS SPAWN) ──────────
# Shrink per-thread stack size (Linux default is 8 MB; 256-512 KB saves massive RAM)
for _stk in (256 * 1024, 512 * 1024):
    try:
        threading.stack_size(_stk)
        break
    except (ValueError, RuntimeError):
        continue

# More aggressive Python GC so dead Telethon update objects don't pile up in RAM
gc.set_threshold(500, 5, 5)

# Optional Linux glibc malloc_trim(0) handle to return freed C++/Python heap to OS
_libc_malloc_trim = None
try:
    _libc = ctypes.CDLL("libc.so.6")
    _fn = getattr(_libc, "malloc_trim", None)
    if _fn is not None:
        _fn.argtypes = [ctypes.c_size_t]
        _fn.restype = ctypes.c_int
        _libc_malloc_trim = _fn
except Exception:
    _libc_malloc_trim = None

from telegram import (
    Update, InlineKeyboardButton, InlineKeyboardMarkup,
    ReplyKeyboardMarkup, KeyboardButton
)
from telegram.ext import (
    Application, CommandHandler, MessageHandler,
    CallbackQueryHandler, ContextTypes, ConversationHandler, filters
)
from telethon import TelegramClient, events
from telethon.sessions import StringSession
from telethon.utils import get_peer_id
from telethon.errors import (
    SessionPasswordNeededError, PhoneCodeInvalidError,
    PhoneCodeExpiredError, PasswordHashInvalidError,
    PhoneNumberInvalidError, PhoneNumberBannedError,
    PhoneNumberFloodError, FloodWaitError,
    AuthKeyUnregisteredError, AuthKeyInvalidError,
    UserDeactivatedError, UserDeactivatedBanError
)
from telethon.tl.functions.channels import (
    JoinChannelRequest, LeaveChannelRequest, GetFullChannelRequest
)
from telethon.tl.functions.messages import (
    CheckChatInviteRequest, ImportChatInviteRequest,
    GetFullChatRequest, DeleteChatUserRequest
)
from telethon.tl.functions.phone import (
    LeaveGroupCallRequest, EditGroupCallParticipantRequest
)
from telethon.tl.types import (
    InputPeerSelf, InputPeerUser, InputChannel,
    UpdateGroupCallParticipants, Channel
)

# Lazy-loaded PyTgCalls references (keeps startup RAM ultra-low on small hosting)
_pytgcalls_loaded = False
_pytgcalls_supports_cache_dur = False
PyTgCalls = None
GroupCallConfig = None
NoActiveGroupCall = None
NotInCallError = None
MTProtoClientNotConnected = None


def _ensure_pytgcalls():
    """Import PyTgCalls only when joining a live to prevent startup OOM Kill."""
    global _pytgcalls_loaded, _pytgcalls_supports_cache_dur
    global PyTgCalls, GroupCallConfig
    global NoActiveGroupCall, NotInCallError, MTProtoClientNotConnected
    if _pytgcalls_loaded:
        return
    from pytgcalls import PyTgCalls as _PTC
    from pytgcalls.types import GroupCallConfig as _GCC
    from pytgcalls.exceptions import (
        NoActiveGroupCall as _NAGC,
        NotInCallError as _NICE,
        MTProtoClientNotConnected as _MCNC,
    )
    PyTgCalls = _PTC
    GroupCallConfig = _GCC
    NoActiveGroupCall = _NAGC
    NotInCallError = _NICE
    MTProtoClientNotConnected = _MCNC
    try:
        _pytgcalls_supports_cache_dur = (
            "cache_duration" in inspect.signature(_PTC.__init__).parameters
        )
    except Exception:
        _pytgcalls_supports_cache_dur = False
    _pytgcalls_loaded = True


# ── Styled Inline Button (Bot API 9.4+) ──────────────────────
class Btn(InlineKeyboardButton):
    """InlineKeyboardButton with style support (Bot API 9.4+)."""
    def __init__(self, *args, style: str = "", **kwargs):
        super().__init__(*args, **kwargs)
        self._style = style

    def to_dict(self, *args, **kwargs):
        d = super().to_dict(*args, **kwargs)
        if getattr(self, "_style", ""):
            d["style"] = self._style
        return d


# ── Styled Reply Keyboard Button (Bot API 9.4+) ───────────────
class SBtn(KeyboardButton):
    """KeyboardButton with style support (Bot API 9.4+)."""
    def __init__(self, *args, style: str = "", **kwargs):
        super().__init__(*args, **kwargs)
        self._style = style

    def to_dict(self, *args, **kwargs):
        d = super().to_dict(*args, **kwargs)
        if getattr(self, "_style", ""):
            d["style"] = self._style
        return d


def _h(s) -> str:
    """Escape text safely for Telegram HTML parse mode."""
    return html.escape(str(s or ""))


_PHONE_RE = re.compile(r"\+?\d[\d\s\-]{7,}\d")
_TOKEN_RE = re.compile(r"\b\d{6,}:[A-Za-z0-9_\-]{20,}\b")
_PROXY_CRED_RE = re.compile(r"(socks[45]|https?)://[^\s/@:]+:[^\s/@]+@", re.I)
_LONG_SECRET_RE = re.compile(r"\b[A-Za-z0-9_\-+/=]{60,}\b")


def _redact(text) -> str:
    """Mask phone numbers, bot tokens, proxy credentials, long secrets."""
    out = str(text or "")
    out = _TOKEN_RE.sub("<redacted-token>", out)
    out = _PROXY_CRED_RE.sub(r"\1://<redacted>@", out)
    out = _PHONE_RE.sub(lambda m: (m.group(0)[:3] + "***" + m.group(0)[-2:])
                         if len(re.sub(r"\D", "", m.group(0))) >= 9 else m.group(0), out)
    out = _LONG_SECRET_RE.sub("<redacted>", out)
    return out


class _RedactLogFilter(logging.Filter):
    def filter(self, record):
        try:
            record.msg = _redact(record.getMessage())
            record.args = ()
        except Exception:
            pass
        return True


logging.basicConfig(
    format="%(asctime)s - %(levelname)s - %(message)s",
    level=logging.INFO
)
# Silence noisy library logs to save CPU & disk I/O
for _noisy in (
    "httpx", "httpcore", "telegram", "telethon",
    "pytgcalls", "ntgcalls", "aiohttp.access"
):
    logging.getLogger(_noisy).setLevel(logging.WARNING)
for _handler in logging.getLogger().handlers:
    _handler.addFilter(_RedactLogFilter())

# ════════════════════════════════════════════════════
# 🇧🇩 BOT CONFIGURATION — সব তথ্য শুধু এই এক জায়গায় বসাবেন
#
# নিচের চারটি লাইনের quotation mark (" ") এর ভেতরে নিজের তথ্য Paste করুন।
# ════════════════════════════════════════════════════

BOT_TOKEN = "9203652839:AAG6DxG05D3DE5GZiEeVfU0jDjhzEj0j7AA"  # <-- এখানে BOT TOKEN পেস্ট করুন (অথবা BOT_TOKEN env var দিন)
OWNER_ID = "8746661403,7195841668"  # একাধিক owner হলে comma দিয়ে আলাদা করুন
API_ID = 36143175
API_HASH = "7e1aa04bf6d659a0de1c82e2f4cb8a00"    # বসানো আছে

# Configuration validation — ভুল/ফাঁকা তথ্য থাকলে শুরুতেই স্পষ্ট Error দেখাবে।
_REQUIRED_VALUES = {
    "BOT_TOKEN": BOT_TOKEN,
    "OWNER_ID": OWNER_ID,
    "API_ID": API_ID,
    "API_HASH": API_HASH,
}
_PLACEHOLDER_PREFIX = "PASTE_YOUR_"
_missing = [
    key for key, value in _REQUIRED_VALUES.items()
    if not str(value).strip()
    or str(value).strip().startswith(_PLACEHOLDER_PREFIX)
]
if _missing:
    raise RuntimeError(
        "প্রথমে bot.py-এর একদম উপরের BOT CONFIGURATION অংশে এই তথ্যগুলো বসান: "
        + ", ".join(_missing)
    )

BOT_TOKEN = BOT_TOKEN.strip()
OWNER_ID  = OWNER_ID.strip()
API_ID    = str(API_ID).strip()
API_HASH  = API_HASH.strip()

_owner_parts = [part.strip() for part in re.split(r"[,\s]+", OWNER_ID) if part.strip()]
if not _owner_parts or not all(part.isdigit() for part in _owner_parts):
    raise RuntimeError("OWNER_ID-তে শুধু Telegram Numeric User ID দিন (একাধিক হলে comma দিয়ে আলাদা করুন)।")
OWNER_IDS = {int(part) for part in _owner_parts}
if not API_ID.isdigit():
    raise RuntimeError("API_ID-তে শুধু সংখ্যার Telegram API ID দিন।")
if ":" not in BOT_TOKEN or len(BOT_TOKEN) < 30:
    raise RuntimeError("BOT_TOKEN সঠিক নয়। @BotFather থেকে পাওয়া সম্পূর্ণ Bot Token দিন।")
if not re.fullmatch(r"[0-9a-fA-F]{32}", API_HASH):
    raise RuntimeError("API_HASH সঠিক নয়। my.telegram.org থেকে পাওয়া 32-character API Hash দিন।")

OWNER_ID = int(_owner_parts[0])  # primary owner (alert/resume-এর জন্য)
API_ID   = int(API_ID)

# ডেটা ফাইলের জায়গা — সবসময় bot.py এর নিজের ফোল্ডারে সেভ হবে
_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.environ.get("DATA_DIR", "").strip() or _SCRIPT_DIR
try:
    os.makedirs(DATA_DIR, exist_ok=True)
except OSError:
    DATA_DIR = _SCRIPT_DIR

ACCOUNTS_FILE     = os.path.join(DATA_DIR, "accounts.json")
ADMIN_FILE        = os.path.join(DATA_DIR, "admins.json")
SETTINGS_FILE     = os.path.join(DATA_DIR, "settings.json")
FIREBASE_KEY_FILE = os.path.join(DATA_DIR, "firebase_key.json")
TOMBSTONES_FILE   = os.path.join(DATA_DIR, "tombstones.json")
CONFIG_META_FILE  = os.path.join(DATA_DIR, "config_meta.json")
try:
    PORT = int(os.environ.get("PORT", "10000"))
    if not (1 <= PORT <= 65535):
        PORT = 10000
except ValueError:
    PORT = 10000

# Firestore collection names
FB_ACCOUNTS_COLLECTION = "live_joiner_accounts"
FB_META_COLLECTION     = "live_joiner_meta"
FB_CONFIG_DOC          = "bot_config"

# ─── MAX-RAM OPTIMIZED TUNING CONSTANTS ───────────────────────────────────────
try:
    KEEPALIVE_INTERVAL = max(25.0, float(os.environ.get("KEEPALIVE_INTERVAL", "50")))
except ValueError:
    KEEPALIVE_INTERVAL = 50.0
WAIT_CHECK_INTERVAL  = 25.0   # Wait-for-Live polling interval (seconds)
REJOIN_CONCURRENCY   = 1      # 1-by-1 rejoin prevents RAM spikes during reconnects
CHECK_CONCURRENCY    = 3      # Lower check concurrency saves peak RAM
LEAVE_CONCURRENCY    = 4      # Fast yet safe clean leave
ENTITY_CACHE_LIMIT   = 10     # Ultra-slim Telethon entity cache (default is 5000!)
MAX_OTP_ATTEMPTS     = 3
MAX_2FA_ATTEMPTS     = 3
ACCOUNTS_PER_PAGE    = 8
MAX_SAVED_CHANNELS   = 15
ERROR_ALERT_COOLDOWN = 30.0

JOIN_RATE_PRESETS = [
    (1, 1.0,  "⚡ 1 ID / 1s (Turbo)"),
    (2, 1.0,  "🚀 2 IDs / 1s (Fast)"),
    (1, 2.0,  "⚖️ 1 ID / 2s (Normal)"),
    (1, 3.0,  "🛡️ 1 ID / 3s (Safe)"),
    (3, 5.0,  "👥 3 IDs / 5s (Batch)"),
    (5, 10.0, "📦 5 IDs / 10s (Big Batch)"),
]

# Legacy speed_mode fallback map (for older settings.json / Firestore configs)
_LEGACY_SPEED_MAP = {
    "ultra":  (1, 2.0),
    "safe":   (1, 3.0),
    "normal": (2, 1.5),
    "fast":   (3, 1.0),
}

DEFAULT_SETTINGS = {
    "join_batch_size": 1,       # How many accounts join per wave (1 - 20)
    "join_interval_sec": 1.0,   # Interval in seconds between waves (0.2 - 300)
    "random_shuffle": False,
    "auto_resume": False,
    "auto_leave_channel": False,
    "auto_remute": False,       # OFF by default: saves huge CPU & RAM on busy livestreams
    "saved_channels": [],
    "resume_sessions": [],
}

_TELETHON_INIT_PARAMS = set(inspect.signature(TelegramClient.__init__).parameters)
_TELETHON_SUPPORTS_ENTITY_LIMIT = "entity_cache_limit" in _TELETHON_INIT_PARAMS
_TELETHON_SUPPORTS_SEQ_UPDATES  = "sequential_updates" in _TELETHON_INIT_PARAMS

# ─── DEVICE PROFILES (Per-Account Unique Fingerprint) ─────────────────────────
DEVICE_PROFILES = [
    {"device_model": "Samsung Galaxy S24 Ultra", "system_version": "Android 14", "app_version": "11.2.1", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Samsung Galaxy S23",       "system_version": "Android 14", "app_version": "11.1.3", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Samsung Galaxy A55 5G",    "system_version": "Android 14", "app_version": "11.2.0", "lang_code": "en", "system_lang_code": "en-GB"},
    {"device_model": "Google Pixel 8 Pro",       "system_version": "Android 15", "app_version": "11.3.0", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Google Pixel 7a",          "system_version": "Android 14", "app_version": "11.1.0", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Xiaomi 14",                "system_version": "Android 14", "app_version": "11.2.2", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Redmi Note 13 Pro",        "system_version": "Android 14", "app_version": "11.0.4", "lang_code": "en", "system_lang_code": "en-IN"},
    {"device_model": "OnePlus 12",               "system_version": "Android 14", "app_version": "11.2.1", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "OnePlus Nord 4",           "system_version": "Android 14", "app_version": "11.1.2", "lang_code": "en", "system_lang_code": "en-GB"},
    {"device_model": "POCO F6",                  "system_version": "Android 14", "app_version": "11.0.8", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Realme GT 6",              "system_version": "Android 14", "app_version": "11.2.0", "lang_code": "en", "system_lang_code": "en-IN"},
    {"device_model": "Vivo V30 Pro",             "system_version": "Android 14", "app_version": "11.1.5", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "OPPO Reno12",              "system_version": "Android 14", "app_version": "11.1.1", "lang_code": "en", "system_lang_code": "en-US"},
    {"device_model": "Nothing Phone (2)",        "system_version": "Android 14", "app_version": "11.2.3", "lang_code": "en", "system_lang_code": "en-GB"},
]

# ─── STATES ────────────────────────────────────────────────────────────────────
(
    MAIN_MENU,
    WAIT_PHONE,
    WAIT_CODE,
    WAIT_2FA,
    WAIT_LINK,
    WAIT_COUNT,
    WAIT_TIMER,
    WAIT_IMPORT,
    WAIT_PROXY,
    WAIT_FIREBASE,
    WAIT_JOIN_RATE,
) = range(11)

_MENU_BUTTON_REGEX = r"^(➕|📋|📥|📤|🩺|📊|🚀|🎯|⚙️|🔴|🔥)"


# ─── ULTRA-LIGHTWEIGHT FIRESTORE REST CLIENT (ZERO firebase-admin / ZERO gRPC) ─
def _b64url(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def _read_der_tlv(data: bytes, offset: int):
    if offset < 0 or offset + 2 > len(data):
        raise ValueError("Invalid DER: truncated header")
    tag = data[offset]
    offset += 1
    length = data[offset]
    offset += 1
    if length & 0x80:
        nbytes = length & 0x7F
        if nbytes == 0 or nbytes > 4 or offset + nbytes > len(data):
            raise ValueError("Invalid DER: bad length")
        length = int.from_bytes(data[offset:offset + nbytes], "big")
        offset += nbytes
    if length < 0 or offset + length > len(data):
        raise ValueError("Invalid DER: truncated value")
    return tag, data[offset:offset + length], offset + length


def _parse_rsa_private_key_pem(pem_str: str):
    """Parse PKCS#8 or PKCS#1 RSA private key PEM using pure Python (zero deps)."""
    lines = [
        ln.strip() for ln in pem_str.strip().splitlines()
        if ln.strip() and not ln.startswith("-----")
    ]
    try:
        der = base64.b64decode("".join(lines), validate=True)
    except Exception:
        raise ValueError("Invalid RSA private key: bad base64")
    tag, seq, _ = _read_der_tlv(der, 0)
    if tag != 0x30:
        raise ValueError("Invalid DER RSA private key")
    pos = 0
    _, _, pos = _read_der_tlv(seq, pos)
    t1, v1, pos = _read_der_tlv(seq, pos)
    if t1 == 0x30:
        t2, v2, _ = _read_der_tlv(seq, pos)
        if t2 != 0x04:
            raise ValueError("Invalid PKCS#8 private key structure")
        tag, pkcs1_seq, _ = _read_der_tlv(v2, 0)
        if tag != 0x30:
            raise ValueError("Invalid wrapped PKCS#1 private key")
        p = 0
        _, _, p = _read_der_tlv(pkcs1_seq, p)
        _, n_bytes, p = _read_der_tlv(pkcs1_seq, p)
        _, _, p = _read_der_tlv(pkcs1_seq, p)
        _, d_bytes, p = _read_der_tlv(pkcs1_seq, p)
    else:
        n_bytes = v1
        _, _, pos = _read_der_tlv(seq, pos)
        _, d_bytes, pos = _read_der_tlv(seq, pos)
    return int.from_bytes(n_bytes, "big"), int.from_bytes(d_bytes, "big")


def _rs256_sign(message: bytes, n: int, d: int) -> bytes:
    """RFC 8017 RSASSA-PKCS1-v1_5 SHA-256 signature in pure Python."""
    k = (n.bit_length() + 7) // 8
    digest = hashlib.sha256(message).digest()
    digest_info = bytes.fromhex("3031300d060960864801650304020105000420") + digest
    ps_len = k - len(digest_info) - 3
    if ps_len < 8:
        raise ValueError("RSA key too short")
    em = b"\x00\x01" + (b"\xff" * ps_len) + b"\x00" + digest_info
    sig_int = pow(int.from_bytes(em, "big"), d, n)
    return sig_int.to_bytes(k, "big")


def _to_fs_value(val):
    if val is None:
        return {"nullValue": None}
    if isinstance(val, bool):
        return {"booleanValue": val}
    if isinstance(val, int):
        return {"integerValue": str(val)}
    if isinstance(val, float):
        return {"doubleValue": val}
    if isinstance(val, str):
        return {"stringValue": val}
    if isinstance(val, (list, tuple)):
        return {"arrayValue": {"values": [_to_fs_value(x) for x in val]}}
    if isinstance(val, dict):
        return {"mapValue": {"fields": {str(k): _to_fs_value(v) for k, v in val.items()}}}
    return {"stringValue": str(val)}


def _from_fs_value(obj: dict):
    if not isinstance(obj, dict):
        return None
    if "nullValue" in obj:
        return None
    if "booleanValue" in obj:
        return bool(obj["booleanValue"])
    if "integerValue" in obj:
        return int(obj["integerValue"])
    if "doubleValue" in obj:
        return float(obj["doubleValue"])
    if "stringValue" in obj:
        return obj["stringValue"]
    if "arrayValue" in obj:
        return [_from_fs_value(x) for x in obj["arrayValue"].get("values", [])]
    if "mapValue" in obj:
        return {k: _from_fs_value(v) for k, v in obj["mapValue"].get("fields", {}).items()}
    return None


def _to_fs_fields(data: dict) -> dict:
    return {str(k): _to_fs_value(v) for k, v in data.items()}


def _from_fs_doc(doc: dict) -> dict:
    fields = doc.get("fields", {})
    return {k: _from_fs_value(v) for k, v in fields.items()}


class LiteFirestoreClient:
    """Zero-gRPC async Cloud Firestore REST client using aiohttp + stdlib RSA."""

    def __init__(self, cred_dict: dict):
        self.project_id = str(cred_dict["project_id"]).strip()
        self.client_email = str(cred_dict["client_email"]).strip()
        self.private_key_id = str(cred_dict.get("private_key_id") or "").strip()
        self._n, self._d = _parse_rsa_private_key_pem(cred_dict["private_key"])
        self._access_token = None
        self._token_expiry = 0.0
        self._token_lock = asyncio.Lock()
        self._base_url = (
            f"https://firestore.googleapis.com/v1/projects/{quote(self.project_id, safe='')}"
            f"/databases/(default)/documents"
        )
        # Proxy/hosting slow হলে 20s-এ token exchange timeout হতো (2026-12-14
        # সকালে live test-এ ধরা পড়েছে) — তাই লম্বা timeout + নিচে retry।
        self._timeout = ClientTimeout(total=20)
        self._session = None

    def _make_jwt(self) -> str:
        now = int(time.time())
        header = {"alg": "RS256", "typ": "JWT"}
        if self.private_key_id:
            header["kid"] = self.private_key_id
        payload = {
            "iss": self.client_email,
            "sub": self.client_email,
            "scope": "https://www.googleapis.com/auth/datastore",
            "aud": "https://firestore.googleapis.com/",
            "iat": now,
            "exp": now + 3500,
        }
        signing_input = (
            _b64url(json.dumps(header, separators=(",", ":")).encode("utf-8"))
            + "."
            + _b64url(json.dumps(payload, separators=(",", ":")).encode("utf-8"))
        )
        sig = _rs256_sign(signing_input.encode("ascii"), self._n, self._d)
        return signing_input + "." + _b64url(sig)

    async def _get_token(self, session: ClientSession) -> str:
        # Self-signed JWT সরাসরি Firestore-এ Bearer হিসেবে পাঠানো হয় —
        # oauth2.googleapis.com token exchange লাগে না, তাই proxy ওই host
        # block করলেও connect হয় এবং 2-3 second-এ sync শুরু হয়।
        async with self._token_lock:
            now = time.time()
            if self._access_token and now < (self._token_expiry - 60):
                return self._access_token
            self._access_token = self._make_jwt()
            self._token_expiry = now + 3500
            return self._access_token

    async def _request(self, method: str, path: str, json_body=None, params=None):
        url = f"{self._base_url}/{path.lstrip('/')}"
        # trust_env=True: hosting-এ proxy থাকলে (HTTPS_PROXY) সেটা use করবে,
        # নাহলে direct connect-এ SSL WRONG_VERSION_NUMBER error আসে।
        # Transient proxy slowdown/timeout-এ একবারেই fail না করে 3 বার try
        # করে (GET/PATCH-set/DELETE — সবগুলোই retry-safe)। Auth/HTTP error
        # (RuntimeError) retry হয় না, ওগুলো আসল সমস্যা।
        last_exc = None
        for attempt in range(3):
            try:
                # Shared session: প্রতিটা request-এ নতুন connection/TLS handshake
                # না করে একই connection reuse — Firebase sync অনেক fast হয়।
                if self._session is None or self._session.closed:
                    from aiohttp import TCPConnector
                    self._session = ClientSession(
                        timeout=self._timeout, trust_env=True,
                        connector=TCPConnector(limit=20, ttl_dns_cache=300),
                    )
                session = self._session
                token = await self._get_token(session)
                headers = {"Authorization": f"Bearer {token}"}
                async with session.request(method, url, headers=headers, json=json_body, params=params) as resp:
                    if resp.status == 404 and method.upper() == "GET":
                        return 404, None
                    text = await resp.text()
                    if resp.status >= 400:
                        raise RuntimeError(f"Firestore error ({resp.status}): {text[:240]}")
                    return resp.status, (json.loads(text) if text.strip() else {})
            except (TimeoutError, asyncio.TimeoutError, ClientError) as exc:
                last_exc = exc
                if attempt < 2:
                    logging.warning(
                        "[FIREBASE] %s %s attempt %d failed (%s), retrying...",
                        method, path, attempt + 1, type(exc).__name__,
                    )
                    await asyncio.sleep(0.5 * (attempt + 1))
        raise last_exc

    async def close(self):
        session, self._session = self._session, None
        if session is not None and not session.closed:
            try:
                await session.close()
            except Exception:
                pass

    async def get_doc(self, collection: str, doc_id: str):
        status, data = await self._request(
            "GET",
            f"{quote(collection, safe='')}/{quote(doc_id, safe='')}"
        )
        if status == 404 or not data:
            return None
        return _from_fs_doc(data)

    async def set_doc(self, collection: str, doc_id: str, data: dict):
        await self._request(
            "PATCH",
            f"{quote(collection, safe='')}/{quote(doc_id, safe='')}",
            json_body={"fields": _to_fs_fields(data)},
        )

    async def delete_doc(self, collection: str, doc_id: str):
        await self._request(
            "DELETE",
            f"{quote(collection, safe='')}/{quote(doc_id, safe='')}",
        )

    async def list_docs(self, collection: str) -> list:
        results = []
        page_token = None
        seen_tokens = set()
        for _page in range(100):
            params = {"pageSize": "300"}
            if page_token:
                params["pageToken"] = page_token
            status, data = await self._request(
                "GET",
                quote(collection, safe=""),
                params=params,
            )
            if status == 404 or not data:
                break
            for doc in data.get("documents", []):
                doc_name = str(doc.get("name", ""))
                doc_id = doc_name.rsplit("/", 1)[-1]
                results.append((doc_id, _from_fs_doc(doc)))
            page_token = data.get("nextPageToken")
            if not page_token or page_token in seen_tokens:
                break
            seen_tokens.add(page_token)
        return results


# ─── RESILIENT STORAGE (LOCAL JSON + RAM MIRROR + LITE FIRESTORE) ─────────────
_memory_accounts = None
current_db_mode  = "local"
db_firebase      = None
fb_project_id    = ""
_state_lock = asyncio.Lock()       # accounts/admins/settings mutation (H4/H6)
_pending_cloud_ops = []            # failed cloud writes retried by watchdog (H3)
_accounts_dirty = False            # RAM mirror newer than disk (H6)


def _load_json(path, default):
    if not os.path.exists(path):
        return default
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, RecursionError) as exc:
        logging.error("Could not read %s: %s", path, exc)
        try:
            backup = f"{path}.corrupt-{int(time.time())}"
            os.replace(path, backup)
            logging.error("Corrupt file preserved as %s", backup)
        except OSError:
            pass
        return default


def _atomic_json_write(path, data) -> bool:
    parent = os.path.dirname(os.path.abspath(path))
    if parent:
        try:
            os.makedirs(parent, exist_ok=True)
        except OSError:
            pass

    payload = json.dumps(data, indent=2, ensure_ascii=False)
    temp_path = f"{path}.{os.getpid()}.{threading.get_ident()}.{random.randint(0, 999999)}.tmp"
    try:
        with open(temp_path, "w", encoding="utf-8") as f:
            f.write(payload)
            f.flush()
            try:
                os.fsync(f.fileno())
            except OSError:
                pass
        try:
            os.chmod(temp_path, 0o600)
        except OSError:
            pass
        os.replace(temp_path, path)
        try:
            os.chmod(path, 0o600)
        except OSError:
            pass
        return True
    except OSError as exc:
        # Direct write করলে crash-এ আসল file corrupt হতে পারে — করব না
        logging.error("Atomic write failed for %s: %s", path, exc)
        return False
    finally:
        if os.path.exists(temp_path):
            try:
                os.remove(temp_path)
            except OSError:
                pass


def _load_tombstones() -> dict:
    value = _load_json(TOMBSTONES_FILE, {})
    if not isinstance(value, dict):
        return {}
    out = {}
    for k, v in value.items():
        try:
            out[str(k)] = int(v)
        except (TypeError, ValueError):
            continue
    return out


def _save_tombstones(tomb: dict) -> bool:
    return _atomic_json_write(TOMBSTONES_FILE, tomb)


def _config_updated_at() -> int:
    value = _load_json(CONFIG_META_FILE, {})
    try:
        return int(value.get("updated_at", 0)) if isinstance(value, dict) else 0
    except (TypeError, ValueError):
        return 0


def _set_config_updated_at(ts: int) -> bool:
    return _atomic_json_write(CONFIG_META_FILE, {"updated_at": int(ts)})


def load_accounts(readonly: bool = False) -> dict:
    """readonly=True: shared view, caller must NOT mutate (L1 fast path)."""
    global _memory_accounts
    if isinstance(_memory_accounts, dict):
        return _memory_accounts if readonly else copy.deepcopy(_memory_accounts)
    if os.path.exists(ACCOUNTS_FILE):
        value = _load_json(ACCOUNTS_FILE, None)
        if isinstance(value, dict):
            parsed = {
                str(k): v for k, v in value.items()
                if isinstance(v, dict) and isinstance(v.get("session"), str) and len(v.get("session", "")) >= 10
            }
            _memory_accounts = copy.deepcopy(parsed)
            return parsed
    _memory_accounts = {}
    return {}


def save_accounts_local(data: dict) -> bool:
    global _memory_accounts, _accounts_dirty
    if not isinstance(data, dict):
        raise ValueError("Accounts data must be a dictionary")
    ok = _atomic_json_write(ACCOUNTS_FILE, data)
    if ok:
        _memory_accounts = copy.deepcopy(data)
        _accounts_dirty = False
    else:
        # Disk failed: keep RAM as source of truth but flag dirty for retry,
        # never pretend disk and RAM agree (H6).
        _memory_accounts = copy.deepcopy(data)
        _accounts_dirty = True
        logging.error("Accounts saved to RAM only; disk write failed (dirty)")
    return ok


def load_admins():
    value = _load_json(ADMIN_FILE, [])
    result = set()
    if isinstance(value, list):
        for x in value:
            if isinstance(x, bool):
                continue
            try:
                uid = int(x)
            except (TypeError, ValueError):
                continue
            if uid > 0:
                result.add(uid)
    return result


def save_admins_local(ids):
    _atomic_json_write(ADMIN_FILE, sorted(int(x) for x in ids))


def _normalize_settings(raw) -> dict:
    s = json.loads(json.dumps(DEFAULT_SETTINGS))
    if not isinstance(raw, dict):
        return s
    # Backward compatibility if migrating from older speed_mode setting
    if "join_batch_size" not in raw and raw.get("speed_mode") in _LEGACY_SPEED_MAP:
        b_def, i_def = _LEGACY_SPEED_MAP[raw["speed_mode"]]
        s["join_batch_size"] = b_def
        s["join_interval_sec"] = i_def
    try:
        bs = int(raw.get("join_batch_size", s["join_batch_size"]))
        if 1 <= bs <= 20:
            s["join_batch_size"] = bs
    except (TypeError, ValueError):
        pass
    try:
        iv = round(float(raw.get("join_interval_sec", s["join_interval_sec"])), 2)
        if 0.2 <= iv <= 300.0:
            s["join_interval_sec"] = iv
    except (TypeError, ValueError):
        pass
    for bkey in ("random_shuffle", "auto_resume", "auto_leave_channel", "auto_remute"):
        if isinstance(raw.get(bkey), bool):
            s[bkey] = raw[bkey]
    if isinstance(raw.get("saved_channels"), list):
        cleaned_ch = []
        seen = set()
        for item in raw["saved_channels"]:
            if isinstance(item, dict) and item.get("link"):
                lk = str(item["link"]).strip()
                if lk and lk not in seen:
                    seen.add(lk)
                    cleaned_ch.append({
                        "link": lk,
                        "label": str(item.get("label") or lk).strip()[:32],
                    })
        s["saved_channels"] = cleaned_ch[:MAX_SAVED_CHANNELS]
    if isinstance(raw.get("resume_sessions"), list):
        cleaned_res = []
        for item in raw["resume_sessions"]:
            if isinstance(item, dict) and item.get("link") and item.get("chat_id"):
                try:
                    cleaned_res.append({
                        "chat_id": int(item["chat_id"]),
                        "user_id": int(item.get("user_id") or item["chat_id"]),
                        "link": str(item["link"]).strip(),
                        "count": max(1, int(item.get("count", 1))),
                        "timer_mins": max(0, int(item.get("timer_mins", 0))),
                        "expires_at_epoch": (
                            float(item["expires_at_epoch"])
                            if item.get("expires_at_epoch") is not None else None
                        ),
                    })
                except (TypeError, ValueError):
                    pass
        s["resume_sessions"] = cleaned_res[:10]
    return s


def load_settings() -> dict:
    return _normalize_settings(_load_json(SETTINGS_FILE, {}))


def save_settings_local(s: dict):
    _atomic_json_write(SETTINGS_FILE, s)


admins = load_admins()
bot_settings = load_settings()

_BN_DIGITS = str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789")


def _get_join_rate() -> tuple:
    """Return validated (batch_size: int, interval_sec: float)."""
    try:
        b = max(1, min(20, int(bot_settings.get("join_batch_size", 1))))
    except (TypeError, ValueError):
        b = 1
    try:
        iv = round(max(0.2, min(300.0, float(bot_settings.get("join_interval_sec", 1.0)))), 2)
    except (TypeError, ValueError):
        iv = 1.0
    return b, iv


def _fmt_sec(sec: float) -> str:
    val = round(float(sec), 2)
    if val.is_integer():
        return f"{int(val)}s"
    return f"{val:g}s"


def _format_join_rate(batch: int = None, interval: float = None) -> str:
    b, iv = _get_join_rate()
    if batch is not None:
        b = batch
    if interval is not None:
        iv = interval
    unit = "ID" if b == 1 else "IDs"
    return f"{b} {unit} / {_fmt_sec(iv)}"


def _estimate_join_seconds(total: int, batch: int = None, interval: float = None) -> int:
    b, iv = _get_join_rate()
    if batch is not None:
        b = batch
    if interval is not None:
        iv = interval
    if total <= 0:
        return 0
    waves = (total + b - 1) // b
    return max(2, int(round((waves - 1) * iv)) + 3)


def _parse_join_rate_text(raw: str) -> tuple:
    """Parse user custom rate like '1 1', '2 5', '3/10', '1 0.5' (supports Bangla digits)."""
    cleaned = (raw or "").translate(_BN_DIGITS).strip()
    nums = re.findall(r"\d+(?:\.\d+)?", cleaned)
    if len(nums) < 2:
        raise ValueError(
            "দুটি সংখ্যা দিন: প্রথমে কয়টি আইডি, পরে কত সেকেন্ড।\n"
            "উদাহরণ: 1 1  অথবা  2 5  অথবা  1 0.5"
        )
    try:
        batch_f = float(nums[0])
        if not batch_f.is_integer():
            raise ValueError("আইডি সংখ্যা পূর্ণসংখ্যা হতে হবে (যেমন 1, 2, 3)।")
        batch = int(batch_f)
        interval = round(float(nums[1]), 2)
    except ValueError as exc:
        raise ValueError(str(exc))

    if not (1 <= batch <= 20):
        raise ValueError("প্রতি বারে আইডি সংখ্যা 1 থেকে 20 এর মধ্যে দিন।")
    if not (0.2 <= interval <= 300.0):
        raise ValueError("সময় 0.2 থেকে 300 সেকেন্ডের মধ্যে দিন।")
    return batch, interval


# ─── FIREBASE SYNC HELPERS ────────────────────────────────────────────────────
def validate_firebase_service_account(raw_text: str) -> dict:
    cleaned = (
        (raw_text or "")
        .replace("\ufeff", "")
        .replace("“", '"')
        .replace("”", '"')
        .replace("‘", "'")
        .replace("’", "'")
        .strip()
    )
    data = json.loads(cleaned)
    if not isinstance(data, dict):
        raise ValueError("JSON root must be an object.")
    required = ("type", "project_id", "private_key", "client_email")
    missing = [k for k in required if not data.get(k)]
    if missing:
        raise ValueError(f"Not a Firebase Service Account JSON (missing: {', '.join(missing)}).")
    if data.get("type") != "service_account":
        raise ValueError("JSON 'type' must be 'service_account'.")
    _parse_rsa_private_key_pem(data["private_key"])
    token_uri = str(data.get("token_uri") or "https://oauth2.googleapis.com/token").strip()
    if token_uri != "https://oauth2.googleapis.com/token":
        raise ValueError("Service Account token_uri must be https://oauth2.googleapis.com/token")
    return data


def _entry_ts(info) -> int:
    try:
        return int((info or {}).get("updated_at") or 0)
    except (TypeError, ValueError):
        return 0


def _merge_accounts(local: dict, cloud: dict, local_tomb: dict, cloud_tomb: dict):
    """Last-writer-wins merge with tombstones (H2). Pure/testable.
    Returns (merged, to_push, pulled, tombstones_to_push, merged_tombstones).
    Missing updated_at counts as 0 (old docs), so any stamped record wins."""
    merged, to_push, tomb_push = {}, [], []
    pulled = 0
    tomb = dict(local_tomb)
    for ph, ts in cloud_tomb.items():
        tomb[ph] = max(tomb.get(ph, 0), int(ts))
    for phone in set(local) | set(cloud) | set(tomb):
        loc, clo = local.get(phone), cloud.get(phone)
        lts, cts, tts = _entry_ts(loc), _entry_ts(clo), int(tomb.get(phone, 0))
        if tts and tts >= max(lts, cts):
            if clo is not None:
                tomb_push.append((phone, tts))
            continue
        if clo is not None and (loc is None or cts > lts):
            merged[phone] = dict(clo)
            if loc is None or loc.get("session") != clo.get("session"):
                pulled += 1
        elif loc is not None:
            merged[phone] = dict(loc)
            if clo is None or cts < lts or clo.get("session") != loc.get("session") \
                    or clo.get("proxy") != loc.get("proxy") or clo.get("name") != loc.get("name"):
                to_push.append((phone, dict(loc)))
        if phone in tomb and max(lts, cts) > tts:
            tomb.pop(phone, None)  # re-added after deletion
    return merged, to_push, pulled, tomb_push, tomb


async def fb_upsert_account(phone: str, info: dict) -> bool:
    if current_db_mode != "firebase" or db_firebase is None:
        return True  # local mode: nothing owed to cloud
    try:
        payload = dict(info)
        payload["phone"] = phone
        payload["updated_at"] = _entry_ts(info) or int(time.time())
        payload.pop("deleted", None)
        await db_firebase.set_doc(FB_ACCOUNTS_COLLECTION, phone, payload)
        return True
    except Exception as exc:
        logging.error("[FIREBASE] Failed to save account: %s", _redact(exc))
        return False


async def fb_delete_account(phone: str, deleted_at: int = None) -> bool:
    """Write a tombstone instead of hard-deleting, so sync cannot
    resurrect the account from another copy (H2)."""
    if current_db_mode != "firebase" or db_firebase is None:
        return True
    try:
        await db_firebase.set_doc(FB_ACCOUNTS_COLLECTION, phone, {
            "phone": phone, "deleted": True,
            "deleted_at": int(deleted_at or time.time()),
            "updated_at": int(deleted_at or time.time()),
        })
        return True
    except Exception as exc:
        logging.error("[FIREBASE] Failed to delete account: %s", _redact(exc))
        return False


async def fb_delete_all_accounts(phones=None, deleted_at: int = None) -> bool:
    if current_db_mode != "firebase" or db_firebase is None:
        return True
    try:
        if phones is None:
            docs = await db_firebase.list_docs(FB_ACCOUNTS_COLLECTION)
            phones = [doc_id for doc_id, d in docs if not d.get("deleted")]
        sem = asyncio.Semaphore(8)
        ts = int(deleted_at or time.time())

        async def _del(doc_id: str):
            async with sem:
                ok = await fb_delete_account(doc_id, ts)
                if not ok:
                    raise RuntimeError("tombstone write failed")

        await asyncio.gather(*(_del(p) for p in phones))
        return True
    except Exception as exc:
        logging.error("[FIREBASE] Failed to delete all accounts: %s", _redact(exc))
        return False


async def fb_save_config() -> bool:
    if current_db_mode != "firebase" or db_firebase is None:
        return True
    try:
        await db_firebase.set_doc(
            FB_META_COLLECTION,
            FB_CONFIG_DOC,
            {
                "admins": sorted(int(x) for x in admins),
                "settings": bot_settings,
                "updated_at": _config_updated_at() or int(time.time()),
            },
        )
        return True
    except Exception as exc:
        logging.error("[FIREBASE] Failed to save config: %s", _redact(exc))
        return False


def _queue_cloud_op(op: dict):
    key = (op.get("kind"), op.get("phone"))
    _pending_cloud_ops[:] = [
        o for o in _pending_cloud_ops if (o.get("kind"), o.get("phone")) != key
    ]
    _pending_cloud_ops.append(op)


async def _retry_pending_cloud():
    """Watchdog retries failed cloud writes (H3)."""
    if not _pending_cloud_ops or current_db_mode != "firebase" or db_firebase is None:
        return
    ops, _pending_cloud_ops[:] = list(_pending_cloud_ops), []
    for op in ops:
        kind = op.get("kind")
        if kind == "upsert":
            ok = await fb_upsert_account(op["phone"], op["info"])
        elif kind == "delete":
            ok = await fb_delete_account(op["phone"], op.get("deleted_at"))
        elif kind == "clear":
            ok = await fb_delete_all_accounts(op.get("phones"), op.get("deleted_at"))
        elif kind == "config":
            ok = await fb_save_config()
        else:
            ok = True
        if not ok:
            _queue_cloud_op(op)
    if _accounts_dirty:
        save_accounts_local(load_accounts())


async def fb_sync_all() -> dict:
    global admins, bot_settings
    if current_db_mode != "firebase" or db_firebase is None:
        raise RuntimeError("Firebase is not connected.")

    async with _state_lock:
        local_accs = load_accounts()
        fb_docs = await db_firebase.list_docs(FB_ACCOUNTS_COLLECTION)
        cloud, cloud_tomb = {}, {}
        for doc_id, d in fb_docs:
            phone = str(d.get("phone") or doc_id).strip()
            if not phone:
                continue
            if d.get("deleted"):
                try:
                    cloud_tomb[phone] = int(d.get("deleted_at") or d.get("updated_at") or 0)
                except (TypeError, ValueError):
                    cloud_tomb[phone] = 0
                continue
            session = str(d.get("session") or "").strip()
            if len(session) < 20:
                continue
            entry = {
                "name": str(d.get("name") or phone).strip(),
                "session": session,
                "device": _resolve_device(phone, d),
                "updated_at": _entry_ts(d),
            }
            if d.get("proxy"):
                entry["proxy"] = str(d["proxy"]).strip()
            cloud[phone] = entry

        merged, to_push, pulled, tomb_push, tomb = _merge_accounts(
            local_accs, cloud, _load_tombstones(), cloud_tomb
        )
        _save_tombstones(tomb)

        sem = asyncio.Semaphore(6)

        async def _push(phone: str, info: dict):
            async with sem:
                if not await fb_upsert_account(phone, info):
                    _queue_cloud_op({"kind": "upsert", "phone": phone, "info": info})

        async def _push_tomb(phone: str, ts: int):
            async with sem:
                if not await fb_delete_account(phone, ts):
                    _queue_cloud_op({"kind": "delete", "phone": phone, "deleted_at": ts})

        await asyncio.gather(
            *(_push(ph, inf) for ph, inf in to_push),
            *(_push_tomb(ph, ts) for ph, ts in tomb_push),
        )
        save_accounts_local(merged)

        # Config: last-writer-wins by updated_at, no union (H2).
        cfg = await db_firebase.get_doc(FB_META_COLLECTION, FB_CONFIG_DOC)
        cloud_ts = _entry_ts(cfg) if isinstance(cfg, dict) else 0
        local_ts = _config_updated_at()
        if isinstance(cfg, dict) and cloud_ts > local_ts:
            fb_admins = set()
            if isinstance(cfg.get("admins"), list):
                for x in cfg["admins"]:
                    try:
                        fb_admins.add(int(x))
                    except (TypeError, ValueError):
                        pass
            fb_admins.difference_update(OWNER_IDS)
            admins.clear()
            admins.update(fb_admins)
            save_admins_local(admins)
            if isinstance(cfg.get("settings"), dict):
                cloud_s = _normalize_settings(cfg["settings"])
                cloud_s["resume_sessions"] = bot_settings.get("resume_sessions", [])
                bot_settings.clear()
                bot_settings.update(cloud_s)
                save_settings_local(bot_settings)
            _set_config_updated_at(cloud_ts)
        else:
            if not local_ts:
                _set_config_updated_at(int(time.time()))
            if not await fb_save_config():
                _queue_cloud_op({"kind": "config"})

        return {
            "pulled": pulled,
            "pushed": len(to_push),
            "total_accounts": len(merged),
            "total_admins": len(admins),
        }


async def fb_connect_with_cred(cred_dict: dict) -> dict:
    global current_db_mode, db_firebase, fb_project_id
    client = LiteFirestoreClient(cred_dict)
    old_client, old_mode, old_project = db_firebase, current_db_mode, fb_project_id
    try:
        await client.get_doc(FB_META_COLLECTION, FB_CONFIG_DOC)
        db_firebase = client
        current_db_mode = "firebase"
        fb_project_id = client.project_id
        stats = await fb_sync_all()
    except Exception:
        # Roll back mode cleanly and close the failed client (M4/M5).
        db_firebase, current_db_mode, fb_project_id = old_client, old_mode, old_project
        await client.close()
        raise
    if old_client is not None and old_client is not client:
        await old_client.close()
    if not _atomic_json_write(FIREBASE_KEY_FILE, cred_dict):
        stats["key_saved"] = False
        logging.error("Firebase connected but key file could not be saved; "
                      "it will not auto-connect after restart")
    else:
        stats["key_saved"] = True
    logging.info("✅ Lite Firebase Firestore connected (project: %s)", fb_project_id)
    return stats


def fb_disconnect(delete_key: bool = False):
    global current_db_mode, db_firebase, fb_project_id
    client, db_firebase = db_firebase, None
    current_db_mode = "local"
    fb_project_id = ""
    if client is not None:
        _spawn_bg(client.close())
    # শুধু owner নিজে Disconnect চাপলেই key মুছবে; network fail-এ নয়
    if delete_key and os.path.exists(FIREBASE_KEY_FILE):
        try:
            os.remove(FIREBASE_KEY_FILE)
        except OSError:
            pass


async def init_firebase_from_file():
    if not os.path.exists(FIREBASE_KEY_FILE):
        return
    try:
        def _read_key():
            with open(FIREBASE_KEY_FILE, "r", encoding="utf-8") as fh:
                return fh.read()

        cred_dict = validate_firebase_service_account(await asyncio.to_thread(_read_key))
        stats = await fb_connect_with_cred(cred_dict)
        print(
            f"✅ Firebase Auto-Connected ({fb_project_id}) — "
            f"Pulled: {stats['pulled']}, Pushed: {stats['pushed']}, Total: {stats['total_accounts']}",
            flush=True
        )
    except Exception as exc:
        logging.error("❌ Firebase Auto-Connect failed (using Local JSON): %s", _redact(exc))
        fb_disconnect()


_bg_tasks = set()


def _spawn_bg(coro):
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        coro.close()
        logging.warning("Background task dropped: no running event loop")
        return
    task = loop.create_task(coro)
    _bg_tasks.add(task)

    def _done(t):
        _bg_tasks.discard(t)
        if not t.cancelled() and t.exception() is not None:
            logging.error("Background task failed: %s", _redact(t.exception()))

    task.add_done_callback(_done)
    return task


async def persist_account(phone: str, info: dict) -> tuple:
    async with _state_lock:
        info = dict(info)
        info["updated_at"] = int(time.time())
        accs = load_accounts()
        old = accs.get(phone)
        accs[phone] = info
        disk_ok = save_accounts_local(accs)
        tomb = _load_tombstones()
        if phone in tomb:
            tomb.pop(phone, None)
            _save_tombstones(tomb)
        cloud_ok = await fb_upsert_account(phone, info)
        if not cloud_ok:
            _queue_cloud_op({"kind": "upsert", "phone": phone, "info": info})
    if old and old.get("session") != info.get("session"):
        await _drop_client(phone)  # stale cached client (L9)
        call_engines.pop(phone, None)
    return disk_ok, cloud_ok


async def persist_remove_account(phone: str) -> tuple:
    async with _state_lock:
        ts = int(time.time())
        accs = load_accounts()
        accs.pop(phone, None)
        disk_ok = save_accounts_local(accs)
        tomb = _load_tombstones()
        tomb[phone] = ts
        _save_tombstones(tomb)
        cloud_ok = await fb_delete_account(phone, ts)
        if not cloud_ok:
            _queue_cloud_op({"kind": "delete", "phone": phone, "deleted_at": ts})
    return disk_ok, cloud_ok


async def persist_clear_accounts() -> tuple:
    async with _state_lock:
        ts = int(time.time())
        phones = list(load_accounts().keys())
        disk_ok = save_accounts_local({})
        tomb = _load_tombstones()
        for ph in phones:
            tomb[ph] = ts
        _save_tombstones(tomb)
        cloud_ok = await fb_delete_all_accounts(phones, ts)
        if not cloud_ok:
            _queue_cloud_op({"kind": "clear", "phones": phones, "deleted_at": ts})
    return disk_ok, cloud_ok


async def persist_config() -> bool:
    async with _state_lock:
        _set_config_updated_at(int(time.time()))
        save_admins_local(admins)
        save_settings_local(bot_settings)
        cloud_ok = await fb_save_config()
        if not cloud_ok:
            _queue_cloud_op({"kind": "config"})
    return cloud_ok


def _sync_resume_state_bg():
    snaps = []
    for sid, sess in list(live_sessions.items()):
        phones = sess.get("phones", [])
        if not phones:
            continue
        snaps.append({
            "chat_id": int(sess["owner_chat_id"]),
            "user_id": int(sess.get("owner_user_id") or sess["owner_chat_id"]),
            "link": str(sess["link"]),
            "count": len(phones),
            "timer_mins": int(sess.get("timer_mins", 0)),
            "expires_at_epoch": sess.get("expires_at_epoch"),
        })
    bot_settings["resume_sessions"] = snaps[:10]
    save_settings_local(bot_settings)
    if current_db_mode == "firebase" and db_firebase is not None:
        _spawn_bg(fb_save_config())


# ─── MEMORY RECLAIMER & TELEMETRY ────────────────────────────────────────────
_base_ram_mb = 0.0


def _process_ram_mb() -> float:
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    kb = int(line.split()[1])
                    return round(kb / 1024.0, 1)
    except Exception:
        pass
    return 0.0


def _prune_telethon_caches():
    """Trim Telethon in-memory entity caches on active clients to keep RAM flat."""
    pruned = 0
    for phone, state in list(live_state.items()):
        client = state.get("client")
        if client is None:
            continue
        sess = getattr(client, "session", None)
        ents = getattr(sess, "_entities", None)
        if isinstance(ents, set) and len(ents) > 8:
            keep_ids = {
                state.get("me_id", 0),
                state.get("chat_id", 0),
                abs(state.get("chat_id", 0)),
                state.get("raw_entity_id", 0),
            }
            kept = {row for row in ents if row and row[0] in keep_ids}
            pruned += len(ents) - len(kept)
            ents.clear()
            ents.update(kept)
    return pruned


_last_reclaim_at = 0.0


def _reclaim_memory(prune_caches: bool = True, force: bool = False) -> tuple:
    """Run entity cache prune + Python GC + malloc_trim, throttled (L2)."""
    global _last_reclaim_at
    now = time.time()
    if not force and now - _last_reclaim_at < 30:
        ram = _process_ram_mb()
        return ram, ram
    _last_reclaim_at = now
    before = _process_ram_mb()
    if prune_caches:
        _prune_telethon_caches()
    gc.collect()
    if _libc_malloc_trim is not None:
        try:
            _libc_malloc_trim(0)
        except Exception:
            pass
    after = _process_ram_mb()
    return before, after


async def _cleanup_idle_clients():
    """Disconnect any cached Telethon clients not currently used in a live."""
    dropped = 0
    for phone in list(active_clients.keys()):
        if phone not in live_state and phone not in {k[1] for k in pending_clients}:
            _drop_engine(phone)
            await _drop_client(phone)
            dropped += 1
    return dropped


# ─── DEVICE & PROXY HELPERS ────────────────────────────────────────────────────
def _deterministic_device(phone: str) -> dict:
    digest = hashlib.sha256(phone.encode("utf-8")).digest()
    idx = int.from_bytes(digest[:4], "big") % len(DEVICE_PROFILES)
    return dict(DEVICE_PROFILES[idx])


def _random_device() -> dict:
    return dict(random.choice(DEVICE_PROFILES))


def _resolve_device(phone: str, info: dict = None) -> dict:
    dev = (info or {}).get("device") if isinstance(info, dict) else None
    if isinstance(dev, dict) and dev.get("device_model") and dev.get("system_version"):
        return {
            "device_model": str(dev["device_model"]),
            "system_version": str(dev["system_version"]),
            "app_version": str(dev.get("app_version") or "11.2.0"),
            "lang_code": str(dev.get("lang_code") or "en"),
            "system_lang_code": str(dev.get("system_lang_code") or "en-US"),
        }
    return _deterministic_device(phone)


def parse_proxy_string(proxy_str: str):
    raw = (proxy_str or "").strip()
    if not raw:
        return None

    scheme = "socks5"
    host = None
    port = None
    username = None
    password = None

    if "://" in raw:
        parsed = urlparse(raw)
        scheme = (parsed.scheme or "socks5").lower()
        if scheme == "https":
            scheme = "http"
        if scheme not in ("socks5", "socks4", "http"):
            raise ValueError(f"Unsupported proxy protocol: {scheme}")
        host = parsed.hostname
        port = parsed.port
        username = parsed.username
        password = parsed.password
    else:
        parts = raw.split(":")
        if len(parts) == 2:
            host, port_s = parts
            port = int(port_s)
        elif len(parts) == 4:
            host, port_s, username, password = parts
            port = int(port_s)
        elif len(parts) == 3 and parts[0].lower() in ("socks5", "socks4", "http"):
            scheme, host, port_s = parts[0].lower(), parts[1], parts[2]
            port = int(port_s)
        elif len(parts) == 5 and parts[0].lower() in ("socks5", "socks4", "http"):
            scheme, host, port_s, username, password = (
                parts[0].lower(), parts[1], parts[2], parts[3], parts[4]
            )
            port = int(port_s)
        else:
            raise ValueError(
                "Invalid proxy format. Use socks5://user:pass@host:port or host:port:user:pass"
            )

    if not host or not port or not (1 <= int(port) <= 65535):
        raise ValueError("Invalid proxy host or port.")

    proxy_dict = {
        "proxy_type": scheme,
        "addr": host,
        "port": int(port),
        "rdns": True,
    }
    if username:
        proxy_dict["username"] = username
    if password:
        proxy_dict["password"] = password
    return proxy_dict


def _mask_proxy(proxy_str: str) -> str:
    if not proxy_str:
        return "Direct"
    try:
        p = parse_proxy_string(proxy_str)
        if not p:
            return "Direct"
        auth = "🔐 " if p.get("username") else ""
        return f"{auth}{p['proxy_type']}://{p['addr']}:{p['port']}"
    except Exception:
        return "Invalid"


def _short_link_label(link: str) -> str:
    s = (link or "").strip()
    s = s.replace("https://", "").replace("http://", "")
    if len(s) > 26:
        return s[:23] + "…"
    return s


def parse_import_data(data):
    entries = {}
    invalid = 0
    items = []
    if isinstance(data, dict):
        if "session" in data and "phone" in data:
            items = [(data.get("phone"), data)]
        else:
            items = list(data.items())
    elif isinstance(data, list):
        for item in data:
            if isinstance(item, dict) and "phone" in item:
                items.append((item.get("phone"), item))
            else:
                invalid += 1
    else:
        raise ValueError("File format not recognized")

    for phone_raw, info in items:
        if not isinstance(info, dict):
            invalid += 1
            continue
        session = str(info.get("session") or "").strip()
        phone = re.sub(r"[\s\-()]+", "", str(phone_raw or info.get("phone") or ""))
        if phone and not phone.startswith("+") and phone.isdigit():
            phone = "+" + phone
        if not re.fullmatch(r"\+\d{7,15}", phone or "") or len(session) < 50 \
                or not re.fullmatch(r"[A-Za-z0-9_\-=+/]+", session):
            invalid += 1
            continue
        name = str(info.get("name") or phone).strip()[:64]
        entry = {
            "name": name,
            "session": session,
            "device": _resolve_device(phone, info),
        }
        proxy_val = str(info.get("proxy") or "").strip()
        if proxy_val:
            try:
                parse_proxy_string(proxy_val)
                entry["proxy"] = proxy_val
            except ValueError:
                invalid += 1
                continue
        entries[phone] = entry
    return entries, invalid


# ─── RUNTIME STATE (MULTI-LIVE + WAIT MONITORS) ───────────────────────────────
pending_clients  = {}
active_clients   = {}
live_sessions    = {}   # sid -> session dict
live_handlers    = {}   # phone -> [handlers]
call_engines     = {}   # phone -> PyTgCalls
live_state       = {}   # phone -> lightweight live state dict
wait_monitors    = {}   # wid -> monitor dict
last_dead_phones = {}
_session_seq     = 0
_monitor_seq     = 0
_global_watchdog_task = None
_bot_app_ref = None
_last_error_alert_at = 0.0
_last_mute_at = {}
_reserved_phones = set()  # join চলাকালীন reserve, duplicate join ঠেকাতে
_client_locks = {}  # phone -> asyncio.Lock (একই session-এ দুই client নয়)


def _next_sid() -> str:
    global _session_seq
    _session_seq += 1
    return f"L{_session_seq}-{random.randint(0, 0xFFFF):04x}"


def _next_wid() -> str:
    global _monitor_seq
    _monitor_seq += 1
    return f"W{_monitor_seq}-{random.randint(0, 0xFFFF):04x}"


def _chat_sessions(chat_id: int) -> list:
    return [s for s in live_sessions.values() if s.get("owner_chat_id") == chat_id]


def _free_phones(accs: dict = None) -> list:
    data = accs if accs is not None else load_accounts(readonly=True)
    free = [ph for ph in data.keys() if ph not in live_state and ph not in _reserved_phones]
    if bot_settings.get("random_shuffle"):
        random.shuffle(free)
    return free


# ─── KEYBOARDS & UI HELPERS ────────────────────────────────────────────────────
def main_kb(owner: bool = False):
    rows = [
        [SBtn("➕ Add Account", style="primary"), SBtn("📋 My Accounts", style="primary")],
        [SBtn("📥 Import Accounts", style="primary"), SBtn("📤 Export Accounts", style="primary")],
        [SBtn("🩺 Check Accounts", style="primary"), SBtn("📊 Live Status", style="primary")],
        [SBtn("🚀 Join Live", style="success"), SBtn("🎯 Wait Live", style="primary")],
        [SBtn("⚙️ Settings", style="primary"), SBtn("🔴 Leave Live", style="danger")],
    ]
    if owner:
        rows.append([SBtn("🔥 Firebase DB", style="primary")])
    return ReplyKeyboardMarkup(rows, resize_keyboard=True)


def live_kb(owner: bool = False):
    rows = [
        [SBtn("➕ Add Account", style="primary"), SBtn("📋 My Accounts", style="primary")],
        [SBtn("📥 Import Accounts", style="primary"), SBtn("📤 Export Accounts", style="primary")],
        [SBtn("🩺 Check Accounts", style="primary"), SBtn("📊 Live Status", style="success")],
        [SBtn("🚀 Join Live", style="success"), SBtn("🎯 Wait Live", style="primary")],
        [SBtn("⚙️ Settings", style="primary"), SBtn("🔴 Leave Live", style="danger")],
    ]
    if owner:
        rows.append([SBtn("🔥 Firebase DB", style="primary")])
    return ReplyKeyboardMarkup(rows, resize_keyboard=True)


def _kb_for_chat(chat_id: int, user_id: int = None):
    owner = (user_id in OWNER_IDS) or (chat_id in OWNER_IDS)
    return live_kb(owner) if _chat_sessions(chat_id) else main_kb(owner)


def _progress_bar(done: int, total: int, width: int = 12) -> str:
    if total <= 0:
        return "░" * width
    filled = int(round((done / total) * width))
    filled = max(0, min(width, filled))
    return "█" * filled + "░" * (width - filled)


def _format_duration(seconds: float) -> str:
    sec = max(0, int(seconds))
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h:02d}:{m:02d}:{s:02d}"


def _format_timer_label(mins: int) -> str:
    if mins <= 0:
        return "♾️ Unlimited"
    if mins % 60 == 0:
        h = mins // 60
        return f"⏱️ {h} Hour{'s' if h > 1 else ''}"
    return f"⏱️ {mins} Min"


def is_owner_user(uid) -> bool:
    return uid in OWNER_IDS


def is_owner(update: Update) -> bool:
    return bool(update.effective_user and is_owner_user(update.effective_user.id))


def is_admin_user(uid: int) -> bool:
    return uid in OWNER_IDS or uid in admins


def is_admin(update: Update) -> bool:
    u = update.effective_user
    return bool(u and is_admin_user(u.id))


def _is_private(update: Update) -> bool:
    chat = update.effective_chat
    return bool(chat and chat.type == "private")


def _can_control(uid, owner_chat_id=None, owner_user_id=None) -> bool:
    """Owner always; otherwise only the admin who created it (M1)."""
    if uid in OWNER_IDS:
        return True
    return uid in (owner_user_id, owner_chat_id)


# ─── TELETHON CLIENT MANAGEMENT (ULTRA-LOW RAM) ───────────────────────────────
def _new_client(session_str: str = "", device: dict = None, proxy_str: str = None) -> TelegramClient:
    dev = device or _random_device()
    proxy = parse_proxy_string(proxy_str) if proxy_str else None
    kwargs = {
        "device_model": dev.get("device_model", "Samsung Galaxy S23"),
        "system_version": dev.get("system_version", "Android 14"),
        "app_version": dev.get("app_version", "11.2.0"),
        "lang_code": dev.get("lang_code", "en"),
        "system_lang_code": dev.get("system_lang_code", "en-US"),
        "auto_reconnect": True,
        "connection_retries": 3,
        "retry_delay": 2,
        "request_retries": 2,
        "flood_sleep_threshold": 30,
    }
    if _TELETHON_SUPPORTS_ENTITY_LIMIT:
        kwargs["entity_cache_limit"] = ENTITY_CACHE_LIMIT
    if _TELETHON_SUPPORTS_SEQ_UPDATES:
        kwargs["sequential_updates"] = False
    if proxy is not None:
        kwargs["proxy"] = proxy
    return TelegramClient(StringSession(session_str), API_ID, API_HASH, **kwargs)


def _pending_key(ctx: ContextTypes.DEFAULT_TYPE, phone: str = None):
    uid = ctx.user_data.get("pending_uid")
    return (uid, phone or ctx.user_data.get("phone"))


async def _cleanup_pending(ctx: ContextTypes.DEFAULT_TYPE, phone: str = None):
    target = phone or ctx.user_data.get("phone")
    if target:
        client = pending_clients.pop(_pending_key(ctx, target), None)
        if client is None:  # legacy plain-phone key
            client = pending_clients.pop(target, None)
        if client is not None:
            try:
                await client.disconnect()
            except Exception:
                logging.debug("Pending client disconnect failed", exc_info=True)
    for key in ("phone", "code_hash", "otp_attempts", "2fa_attempts", "pending_device", "pending_uid"):
        ctx.user_data.pop(key, None)


async def _drop_client(phone: str):
    client = active_clients.pop(phone, None)
    if client is not None:
        try:
            await client.disconnect()
        except Exception:
            pass


async def get_client(phone: str, info: dict) -> TelegramClient:
    lock = _client_locks.setdefault(phone, asyncio.Lock())
    async with lock:
        return await _get_client_locked(phone, info)


async def _get_client_locked(phone: str, info: dict) -> TelegramClient:
    session_str = info["session"]
    proxy_str = info.get("proxy")
    device = _resolve_device(phone, info)

    c = active_clients.get(phone)
    if c is not None:
        try:
            if not c.is_connected():
                await c.connect()
            if await c.is_user_authorized():
                return c
        except (AuthKeyUnregisteredError, AuthKeyInvalidError, UserDeactivatedError, UserDeactivatedBanError):
            pass
        except Exception:
            pass
        await _drop_client(phone)
        call_engines.pop(phone, None)

    c = _new_client(session_str, device=device, proxy_str=proxy_str)
    try:
        await c.connect()
    except (AuthKeyUnregisteredError, AuthKeyInvalidError, UserDeactivatedError, UserDeactivatedBanError):
        try:
            await c.disconnect()
        except Exception:
            pass
        raise RuntimeError(
            f"{phone}: Session expired / banned — add this account again with OTP."
        )
    except Exception:
        try:
            await c.disconnect()
        except Exception:
            pass
        raise

    try:
        if not await c.is_user_authorized():
            try:
                await c.disconnect()
            except Exception:
                pass
            raise RuntimeError(
                f"{phone}: Session expired / logged out — add this account again with OTP."
            )
    except RuntimeError:
        raise
    except (AuthKeyUnregisteredError, AuthKeyInvalidError, UserDeactivatedError, UserDeactivatedBanError):
        try:
            await c.disconnect()
        except Exception:
            pass
        raise RuntimeError(
            f"{phone}: Session expired / logged out — add this account again with OTP."
        )

    active_clients[phone] = c
    return c


# ─── /start & MAIN MENU ────────────────────────────────────────────────────────
async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        await update.message.reply_text("⛔ Only owner/admin allowed.")
        return ConversationHandler.END
    await _cleanup_pending(ctx)
    for k in ("proxy_target", "link_mode", "count_mode", "add_more_sid"):
        ctx.user_data.pop(k, None)
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    accs = load_accounts()
    free_cnt = len([ph for ph in accs if ph not in live_state])
    db_badge = (
        f"🔥 Firebase (<code>{_h(fb_project_id)}</code>)"
        if current_db_mode == "firebase"
        else "💾 Local JSON"
    )
    cur_ram = _process_ram_mb()
    ram_line = f"🧠 RAM      » <b>{cur_ram} MB</b>\n" if cur_ram else ""
    rate_str = _format_join_rate()
    await update.message.reply_text(
        f"⚡ <b>LIVE JOINER BOT (MAX-RAM LITE)</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"🎧 Mode     » Listener-Only • Ultra-Low RAM\n"
        f"👥 Accounts » <b>{len(accs)}</b> (Free: {free_cnt})\n"
        f"📡 Active   » <b>{len(live_sessions)}</b> live(s) • <b>{len(wait_monitors)}</b> monitor(s)\n"
        f"⏱️ Join Rate» <b>{rate_str}</b>\n"
        f"🗄️ Database » {db_badge}\n"
        f"{ram_line}"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Choose an option below 👇\n\n"
        f"━━━━━━━━━━━━━━━━━━━━\n"
        f"👨‍💻 <b>Developed by @BDT_DEVELOPER</b>",
        parse_mode="HTML",
        reply_markup=_kb_for_chat(chat_id, uid)
    )
    return MAIN_MENU


async def menu_handler(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        await update.message.reply_text("⛔ Only owner/admin allowed.")
        return ConversationHandler.END
    t = update.message.text or ""
    if "➕" in t:
        return await add_start(update, ctx)
    elif "📋" in t:
        return await show_list(update, ctx)
    elif "📥" in t or "Import" in t:
        return await import_start(update, ctx)
    elif "📤" in t or "Export" in t:
        return await export_accounts(update, ctx)
    elif "🩺" in t or "Check Accounts" in t:
        return await check_accounts_handler(update, ctx)
    elif "📊" in t or "Live Status" in t:
        return await live_status_handler(update, ctx)
    elif "🚀" in t:
        return await live_start(update, ctx)
    elif "🎯" in t or "Wait Live" in t:
        return await wait_live_menu(update, ctx)
    elif "⚙️" in t or "Settings" in t:
        return await settings_panel(update, ctx)
    elif "🔴 Leave Live" in t:
        return await live_leave_reply(update, ctx)
    elif "🔥" in t or "Firebase" in t:
        return await firebase_panel(update, ctx)
    await update.message.reply_text(
        "Please use the buttons 👇",
        reply_markup=_kb_for_chat(update.effective_chat.id, update.effective_user.id)
    )
    return MAIN_MENU


# ─── SETTINGS PANEL (SPEED, SHUFFLE, AUTO-RESUME, REMUTE, FREE RAM)
def _build_settings_panel():
    s = bot_settings
    rate_str = _format_join_rate()
    cur_ram = _process_ram_mb()

    shuf_txt = "ON ✅" if s["random_shuffle"] else "OFF ❌"
    res_txt  = "ON ✅" if s["auto_resume"] else "OFF ❌"
    lch_txt  = "ON ✅" if s["auto_leave_channel"] else "OFF ❌"
    rm_txt   = "ON ✅" if s["auto_remute"] else "OFF (Low RAM)"
    fav_cnt  = len(s.get("saved_channels", []))

    ram_info = f"  🧠 Current RAM   » <b>{cur_ram} MB</b>"

    text = (
        f"⚙️  <b>BOT SETTINGS &amp; RAM TUNING</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  ⏱️ Join Rate       » <b>{rate_str}</b>\n"
        f"  🎲 Random Shuffle  » <b>{shuf_txt}</b>\n"
        f"  🔁 Auto-Resume     » <b>{res_txt}</b>\n"
        f"  🚪 Leave Channel   » <b>{lch_txt}</b>\n"
        f"  🔇 Auto-Remute     » <b>{rm_txt}</b>\n"
        f"  ⭐ Saved Channels  » <b>{fav_cnt}</b>\n"
        f"{ram_info}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Tap any option below to change:"
    )
    markup = InlineKeyboardMarkup([
        [Btn(f"⏱️ Join Rate: {rate_str}", callback_data="cfg_rate_menu", style="primary")],
        [
            Btn(f"🎲 Shuffle: {'ON' if s['random_shuffle'] else 'OFF'}", callback_data="cfg_toggle:random_shuffle", style="success" if s["random_shuffle"] else ""),
            Btn(f"🔁 Auto-Resume: {'ON' if s['auto_resume'] else 'OFF'}", callback_data="cfg_toggle:auto_resume", style="success" if s["auto_resume"] else ""),
        ],
        [
            Btn(f"🚪 Leave Channel: {'ON' if s['auto_leave_channel'] else 'OFF'}", callback_data="cfg_toggle:auto_leave_channel", style="success" if s["auto_leave_channel"] else ""),
            Btn(f"🔇 Auto-Remute: {'ON' if s['auto_remute'] else 'OFF'}", callback_data="cfg_toggle:auto_remute", style="success" if s["auto_remute"] else ""),
        ],
        [
            Btn("🧹 Free RAM Now", callback_data="free_ram_now", style="success"),
            Btn(f"⭐ Saved Channels ({fav_cnt})", callback_data="fav_manage", style="primary"),
        ],
        [Btn("❌ Close", callback_data="close_panel", style="danger")],
    ])
    return text, markup


def _build_join_rate_panel():
    b, iv = _get_join_rate()
    rate_str = _format_join_rate(b, iv)
    eta_100 = _estimate_join_seconds(100, b, iv)

    text = (
        f"⏱️  <b>JOIN RATE SETTINGS</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  👥 Accounts / Wave » <b>{b}</b>\n"
        f"  ⏳ Interval        » <b>Every {_fmt_sec(iv)}</b>\n"
        f"  🚀 Active Rate     » <b>{rate_str}</b>\n"
        f"  📊 100 IDs Est.    » <b>~{eta_100}s</b> ({_format_duration(eta_100)})\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Choose a preset below OR tap <b>✏️ Custom Rate</b>\n"
        f"<i>(Quick command: <code>/rate 1 1</code> or <code>/rate 3 5</code>)</i>"
    )
    rows = []
    for i in range(0, len(JOIN_RATE_PRESETS), 2):
        row = []
        for pb, piv, plabel in JOIN_RATE_PRESETS[i:i + 2]:
            is_cur = (pb == b and abs(piv - iv) < 0.01)
            row.append(Btn(
                ("✅ " + plabel) if is_cur else plabel,
                callback_data=f"cfg_rate_set:{pb}:{piv}",
                style="success" if is_cur else "primary"
            ))
        rows.append(row)
    rows.append([Btn("✏️ Custom Rate (নিজে সেট করুন)", callback_data="cfg_rate_custom", style="success")])
    rows.append([
        Btn("⬅️ Settings", callback_data="cfg_back"),
        Btn("❌ Close", callback_data="close_panel", style="danger"),
    ])
    return text, InlineKeyboardMarkup(rows)


async def settings_panel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    text, markup = _build_settings_panel()
    await update.message.reply_text(text, parse_mode="HTML", reply_markup=markup)
    return MAIN_MENU


async def cmd_rate(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Open Join Rate panel or set immediately via `/rate <ids> <seconds>`."""
    if not is_admin(update):
        return ConversationHandler.END
    if ctx.args:
        raw = " ".join(ctx.args)
        try:
            b, iv = _parse_join_rate_text(raw)
        except ValueError as e:
            await update.message.reply_text(
                f"⚠️ {_h(e)}\n\nExample: <code>/rate 1 1</code> or <code>/rate 2 5</code>",
                parse_mode="HTML"
            )
            return MAIN_MENU
        bot_settings["join_batch_size"] = b
        bot_settings["join_interval_sec"] = iv
        await persist_config()
        text, markup = _build_join_rate_panel()
        await update.message.reply_text(
            f"✅ Join Rate updated to <b>{_format_join_rate(b, iv)}</b>!\n\n" + text,
            parse_mode="HTML",
            reply_markup=markup
        )
        return MAIN_MENU

    text, markup = _build_join_rate_panel()
    await update.message.reply_text(text, parse_mode="HTML", reply_markup=markup)
    return MAIN_MENU


async def cfg_toggle_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    key = q.data.split(":", 1)[1]
    if key in ("random_shuffle", "auto_resume", "auto_leave_channel", "auto_remute"):
        bot_settings[key] = not bool(bot_settings.get(key))
        await persist_config()
        await q.answer(f"Updated: {'ON' if bot_settings[key] else 'OFF'}")
    else:
        await q.answer()
    text, markup = _build_settings_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass


async def cfg_rate_menu_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    text, markup = _build_join_rate_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass
    return MAIN_MENU


async def cfg_rate_set_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    parts = q.data.split(":")
    try:
        b = max(1, min(20, int(parts[1])))
        iv = round(max(0.2, min(300.0, float(parts[2]))), 2)
    except (IndexError, ValueError):
        await q.answer("Invalid preset", show_alert=True)
        return MAIN_MENU
    bot_settings["join_batch_size"] = b
    bot_settings["join_interval_sec"] = iv
    await persist_config()
    await q.answer(f"✅ Join Rate: {_format_join_rate(b, iv)}")
    text, markup = _build_join_rate_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass
    return MAIN_MENU


async def cfg_rate_custom_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    await q.edit_message_text(
        f"✏️  <b>CUSTOM JOIN RATE</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Current: <b>{_format_join_rate()}</b>\n\n"
        f"কয়টি আইডি কত সেকেন্ডে জয়েন করবে তা নিচে লিখুন\n"
        f"Format: <code>IDs Seconds</code>\n\n"
        f"📌 <b>উদাহরণ:</b>\n"
        f"  • <code>1 1</code>   → প্রতি ১ সেকেন্ডে ১টি আইডি\n"
        f"  • <code>2 1</code>   → প্রতি ১ সেকেন্ডে ২টি আইডি\n"
        f"  • <code>1 3</code>   → প্রতি ৩ সেকেন্ডে ১টি আইডি\n"
        f"  • <code>5 10</code>  → প্রতি ১০ সেকেন্ডে ৫টি আইডি\n"
        f"  • <code>1 0.5</code> → প্রতি ০.৫ সেকেন্ডে ১টি আইডি\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Limit: 1–20 IDs | 0.2–300 sec  •  /cancel to go back.",
        parse_mode="HTML"
    )
    return WAIT_JOIN_RATE


async def got_join_rate(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    raw = (update.message.text or "").strip()
    if re.match(_MENU_BUTTON_REGEX, raw):
        return await menu_handler(update, ctx)
    try:
        b, iv = _parse_join_rate_text(raw)
    except ValueError as e:
        await update.message.reply_text(
            f"⚠️ {_h(e)}\n\nআবার লিখুন (যেমন <code>1 1</code> বা <code>2 5</code>) অথবা /cancel।",
            parse_mode="HTML"
        )
        return WAIT_JOIN_RATE

    bot_settings["join_batch_size"] = b
    bot_settings["join_interval_sec"] = iv
    await persist_config()
    text, markup = _build_join_rate_panel()
    await update.message.reply_text(
        f"✅ Join Rate সেট হয়েছে: <b>{_format_join_rate(b, iv)}</b>\n\n" + text,
        parse_mode="HTML",
        reply_markup=markup
    )
    return MAIN_MENU


async def free_ram_now_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    dropped = await _cleanup_idle_clients()
    before, after = _reclaim_memory(prune_caches=True)
    saved = max(0.0, round(before - after, 1))
    await q.answer(
        f"🧹 RAM: {before} → {after} MB (Freed {saved} MB, Idle dropped: {dropped})",
        show_alert=True
    )
    # Refresh whichever panel was open
    msg_text = q.message.text or ""
    try:
        if "SETTINGS" in msg_text:
            text, markup = _build_settings_panel()
        else:
            text, markup = _build_live_status(q.message.chat_id)
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass


# ─── SAVED CHANNELS (FAVORITE LIST) ───────────────────────────────────────────
def _build_favorites_panel():
    favs = bot_settings.get("saved_channels", [])
    buttons = []
    if not favs:
        text = (
            "⭐  <b>SAVED CHANNELS</b>\n"
            "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            "No favorite channels saved yet.\n"
            "Add your regular live channels for 1-tap joining!"
        )
    else:
        lines = [
            "⭐  <b>SAVED CHANNELS</b>",
            "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
        ]
        for idx, item in enumerate(favs):
            lines.append(f"  {idx + 1}. <code>{_h(item['link'])}</code>")
            buttons.append([
                Btn(f"🚀 {_short_link_label(item['label'])}", callback_data=f"fav_quick_join:{idx}", style="success"),
                Btn("🗑️", callback_data=f"fav_del:{idx}", style="danger"),
            ])
        lines.append("▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰")
        text = "\n".join(lines)

    if len(favs) < MAX_SAVED_CHANNELS:
        buttons.append([Btn("➕ Add Channel Link", callback_data="fav_add", style="primary")])
    buttons.append([Btn("⬅️ Settings", callback_data="cfg_back"), Btn("❌ Close", callback_data="close_panel", style="danger")])
    return text, InlineKeyboardMarkup(buttons)


async def fav_manage_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    text, markup = _build_favorites_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass
    return MAIN_MENU


async def cfg_back_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    text, markup = _build_settings_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass


async def fav_add_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    ctx.user_data["link_mode"] = "fav"
    await q.edit_message_text(
        "⭐  <b>ADD SAVED CHANNEL</b>\n"
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        "Send the channel username or invite link to save:\n"
        "• <code>@channelname</code>\n"
        "• <code>t.me/+xxxxxxxx</code>\n\n"
        "Send /cancel to go back.",
        parse_mode="HTML"
    )
    return WAIT_LINK


async def fav_del_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    try:
        idx = int(q.data.split(":", 1)[1])
    except ValueError:
        await q.answer()
        return MAIN_MENU
    favs = bot_settings.get("saved_channels", [])
    if 0 <= idx < len(favs):
        removed = favs.pop(idx)
        await persist_config()
        await q.answer(f"Removed {removed['label']}")
    else:
        await q.answer()
    text, markup = _build_favorites_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass
    return MAIN_MENU


async def fav_save_sid_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    sid = q.data.split(":", 1)[1]
    sess = live_sessions.get(sid)
    if not sess:
        await q.answer("⚠️ Session not found.", show_alert=True)
        return
    if not _can_control(q.from_user.id, sess.get("owner_chat_id"), sess.get("owner_user_id")):
        await q.answer("⛔ This session belongs to another admin.", show_alert=True)
        return
    link = sess["link"]
    favs = bot_settings.setdefault("saved_channels", [])
    if any(x["link"] == link for x in favs):
        await q.answer("⭐ Already saved!", show_alert=True)
        return
    if len(favs) >= MAX_SAVED_CHANNELS:
        await q.answer(f"⚠️ Max {MAX_SAVED_CHANNELS} saved channels allowed.", show_alert=True)
        return
    favs.append({"link": link, "label": _short_link_label(link)})
    await persist_config()
    await q.answer("⭐ Channel saved to favorites!", show_alert=True)


# ─── FIREBASE DATABASE PANEL (OWNER ONLY, ZERO firebase-admin) ────────────────
def _build_firebase_panel():
    accs_count = len(load_accounts(readonly=True))
    admins_count = len(admins)
    if current_db_mode == "firebase" and db_firebase is not None:
        status_line = "🟢 <b>FIREBASE ACTIVE (Ultra-Lite REST)</b>"
        proj_line = f"  📦 Project  » <code>{_h(fb_project_id)}</code>\n"
        buttons = [
            [Btn("🔄 Sync Now (Cloud ⇄ Local)", callback_data="fb_sync", style="success")],
            [Btn("📤 Replace Firebase JSON", callback_data="fb_upload", style="primary")],
            [Btn("🔌 Disconnect Firebase", callback_data="fb_disconnect", style="danger")],
            [Btn("❌ Close", callback_data="close_panel")],
        ]
    else:
        status_line = "🟡 <b>LOCAL JSON ACTIVE</b>"
        proj_line = ""
        buttons = [
            [Btn("📤 Upload Firebase JSON", callback_data="fb_upload", style="primary")],
            [Btn("❌ Close", callback_data="close_panel", style="danger")],
        ]

    text = (
        f"🔥  <b>FIREBASE DATABASE PANEL</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🗄️ Status   » {status_line}\n"
        f"{proj_line}"
        f"  👥 Accounts » <b>{accs_count}</b>\n"
        f"  🛡️ Admins   » <b>{admins_count}</b>\n"
        f"  ⭐ Channels » <b>{len(bot_settings.get('saved_channels', []))}</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Upload your Firebase Service Account <code>.json</code> file to auto-sync accounts, settings, saved channels &amp; auto-resume.\n"
        f"⚠️ <i>Session strings &amp; the Firebase key are stored as plain text (file permission 600). "
        f"Anyone with hosting/Firestore access can take over accounts — keep Firestore rules deny-all for clients.</i>"
    )
    return text, InlineKeyboardMarkup(buttons)


async def firebase_panel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not _is_private(update):
        await update.message.reply_text("⛔ Firebase settings শুধু বটের private chat-এ।")
        return MAIN_MENU
    if not is_owner(update):
        await update.message.reply_text("⛔ Firebase DB settings are for the Owner only.")
        return MAIN_MENU
    text, markup = _build_firebase_panel()
    await update.message.reply_text(text, parse_mode="HTML", reply_markup=markup)
    return MAIN_MENU


async def fb_upload_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_owner_user(q.from_user.id):
        await q.answer("⛔ Owner only!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    ctx.user_data["fb_panel_msg_id"] = q.message.message_id
    await q.edit_message_text(
        "🔥  <b>UPLOAD FIREBASE SERVICE ACCOUNT</b>\n"
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        "Send your Firebase Service Account <code>.json</code> file directly here 👇\n"
        "<i>(Or paste the full JSON text content)</i>\n\n"
        "🛡️ Your message will be auto-deleted immediately for security.\n"
        "Send /cancel to go back.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [Btn("❌ Cancel", callback_data="fb_cancel", style="danger")]
        ])
    )
    return WAIT_FIREBASE


async def fb_cancel_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_owner_user(q.from_user.id):
        await q.answer("⛔ Owner only!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    ctx.user_data.pop("fb_panel_msg_id", None)
    text, markup = _build_firebase_panel()
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass
    return MAIN_MENU


async def got_firebase_input(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_owner(update):
        return ConversationHandler.END
    if not _is_private(update):
        if update.message:
            try:
                await update.message.delete()
            except Exception:
                pass
        return MAIN_MENU

    chat_id = update.effective_chat.id
    msg = update.message
    doc = msg.document if msg else None
    raw_text = ""

    if not doc and msg and msg.text and re.match(_MENU_BUTTON_REGEX, msg.text.strip()):
        ctx.user_data.pop("fb_panel_msg_id", None)
        return await menu_handler(update, ctx)

    try:
        if doc:
            if doc.file_size and doc.file_size > 256 * 1024:
                raise ValueError("File too large for a Firebase Service Account JSON (max 256 KB).")
            tg_file = await doc.get_file()
            buf = io.BytesIO()
            await tg_file.download_to_memory(buf)
            raw_text = buf.getvalue().decode("utf-8")
        else:
            raw_text = (msg.text or "") if msg else ""
    except Exception as e:
        await ctx.bot.send_message(
            chat_id,
            f"❌ Could not read file: {_h(e)}\nPlease upload the .json file again or /cancel.",
            parse_mode="HTML"
        )
        return WAIT_FIREBASE
    finally:
        if msg:
            try:
                await msg.delete()
            except Exception:
                pass

    try:
        cred_dict = validate_firebase_service_account(raw_text)
    except Exception as e:
        await ctx.bot.send_message(
            chat_id,
            f"⚠️ <b>Invalid Firebase JSON:</b>\n<code>{_h(e)}</code>\n\n"
            f"Upload your Firebase Service Account <code>.json</code> file directly, or /cancel.",
            parse_mode="HTML"
        )
        return WAIT_FIREBASE

    status_msg = await ctx.bot.send_message(
        chat_id,
        "⏳ <b>Connecting to Firebase Firestore &amp; syncing...</b>",
        parse_mode="HTML"
    )

    try:
        stats = await fb_connect_with_cred(cred_dict)
    except Exception as e:
        logging.exception("[FIREBASE] Connection failed")
        await status_msg.edit_text(
            f"❌ <b>Firebase connection failed:</b>\n<code>{_h(_redact(e))}</code>\n\n"
            + ("⚠️ This is a network/proxy block on this hosting, not a Firestore problem. "
               "Deploy on normal hosting and Firebase will connect in seconds."
               if "proxy" in str(e).lower() or "403" in str(e)
               else "Make sure Cloud Firestore is created in your Firebase Console."),
            parse_mode="HTML"
        )
        return MAIN_MENU

    ctx.user_data.pop("fb_panel_msg_id", None)
    await status_msg.edit_text(
        f"✅  <b>FIREBASE CONNECTED &amp; SYNCED!</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  📦  Project        » <code>{_h(fb_project_id)}</code>\n"
        f"  ⬇️  Pulled (Cloud) » <b>{stats['pulled']}</b> accounts\n"
        f"  ⬆️  Pushed (Local) » <b>{stats['pushed']}</b> accounts\n"
        f"  👥  Total Accounts » <b>{stats['total_accounts']}</b>\n"
        f"  🛡️  Total Admins   » <b>{stats['total_admins']}</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"All future changes will auto-sync to Firestore."
        + ("" if stats.get("key_saved", True) else
           "\n⚠️ Key file could not be saved on disk — reconnect after restart."),
        parse_mode="HTML"
    )
    await ctx.bot.send_message(
        chat_id,
        "Database is now 🟢 <b>FIREBASE ACTIVE</b> 👇",
        parse_mode="HTML",
        reply_markup=_kb_for_chat(chat_id, OWNER_ID)
    )
    return MAIN_MENU


async def fb_sync_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_owner_user(q.from_user.id):
        await q.answer("⛔ Owner only!", show_alert=True)
        return
    if current_db_mode != "firebase" or db_firebase is None:
        await q.answer("⚠️ Firebase is not connected.", show_alert=True)
        return
    await q.answer("🔄 Syncing with Firestore...")
    try:
        stats = await fb_sync_all()
        text, markup = _build_firebase_panel()
        await q.edit_message_text(
            text
            + f"\n\n✅ <b>Sync Complete:</b> ⬇️ {stats['pulled']} pulled • ⬆️ {stats['pushed']} pushed",
            parse_mode="HTML",
            reply_markup=markup
        )
    except Exception as e:
        await q.edit_message_text(
            f"❌ <b>Sync Failed:</b> <code>{_h(_redact(e))}</code>",
            parse_mode="HTML"
        )


async def fb_disconnect_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_owner_user(q.from_user.id):
        await q.answer("⛔ Owner only!", show_alert=True)
        return
    await q.answer("Disconnecting Firebase...")
    fb_disconnect(delete_key=True)
    text, markup = _build_firebase_panel()
    await q.edit_message_text(
        text + "\n\n🔌 <i>Switched back to Local JSON mode.</i>",
        parse_mode="HTML",
        reply_markup=markup
    )


async def close_panel_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    try:
        await q.message.delete()
    except Exception:
        try:
            await q.edit_message_text("Closed.")
        except Exception:
            pass


# ─── ADD ACCOUNT (BULLETPROOF SAVE + FIREBASE AUTO-SYNC + 2FA AUTO-DELETE) ────
async def add_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await update.message.reply_text("⛔ Account add (OTP/2FA) শুধু বটের private chat-এ করা যাবে।")
        return MAIN_MENU
    await _cleanup_pending(ctx)
    n = len(load_accounts(readonly=True))
    pad = " " * max(0, 13 - len(str(n)))
    await update.message.reply_text(
        f"╭──────────────────────────────╮\n"
        f"│  ➕  ADD NEW ACCOUNT         │\n"
        f"│                              │\n"
        f"│  Already saved: {n} accounts{pad}│\n"
        f"│                              │\n"
        f"│  Send your phone number 👇   │\n"
        f"│  Format › +8801XXXXXXXXX     │\n"
        f"╰──────────────────────────────╯\n\n"
        f"Send /cancel to go back."
    )
    return WAIT_PHONE


async def got_phone(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await _cleanup_pending(ctx)
        return MAIN_MENU

    raw = (update.message.text or "").strip()
    chat_id = update.effective_chat.id
    uid = update.effective_user.id

    if re.match(_MENU_BUTTON_REGEX, raw):
        return await menu_handler(update, ctx)

    phone = re.sub(r"[\s\-()]+", "", raw)
    if phone.isdigit():
        phone = "+" + phone

    if not re.fullmatch(r"\+\d{7,15}", phone):
        await update.message.reply_text(
            "⚠️ Invalid phone number format.\n"
            "Example: <code>+8801712345678</code>\n\n"
            "Send again or /cancel to go back.",
            parse_mode="HTML"
        )
        return WAIT_PHONE

    if phone in load_accounts():
        await update.message.reply_text(
            "⚠️ This number is already saved!",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    await _cleanup_pending(ctx, phone)
    device = _random_device()
    ctx.user_data["phone"] = phone
    ctx.user_data["pending_uid"] = uid
    ctx.user_data["otp_attempts"] = 0
    ctx.user_data["2fa_attempts"] = 0
    ctx.user_data["pending_device"] = device

    status_msg = await update.message.reply_text("⏳ Sending OTP...")
    c = _new_client("", device=device)
    pending_clients[(uid, phone)] = c

    try:
        await c.connect()
        r = await c.send_code_request(phone)
        ctx.user_data["code_hash"] = r.phone_code_hash
        await status_msg.edit_text(
            "📨  <b>OTP SENT!</b>\n"
            "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            "A verification code has been\n"
            "sent to your Telegram app.\n\n"
            "💡 <b>Tip:</b> Send with spaces like <code>1 2 3 4 5</code>\n"
            "so Telegram doesn't expire the code.\n\n"
            "Enter the code below 👇 (or /cancel)",
            parse_mode="HTML"
        )
        return WAIT_CODE
    except PhoneNumberInvalidError:
        await _cleanup_pending(ctx, phone)
        await status_msg.edit_text("❌ Invalid Telegram phone number. Check country code and try again.")
        return WAIT_PHONE
    except PhoneNumberBannedError:
        await _cleanup_pending(ctx, phone)
        await status_msg.edit_text("🚫 This phone number is banned by Telegram.")
        await update.message.reply_text("Main menu 👇", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU
    except PhoneNumberFloodError:
        await _cleanup_pending(ctx, phone)
        await status_msg.edit_text("⏳ Too many OTP attempts on this number. Try again later.")
        await update.message.reply_text("Main menu 👇", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU
    except FloodWaitError as e:
        await _cleanup_pending(ctx, phone)
        await status_msg.edit_text(f"⏳ Please wait {e.seconds} seconds and try again.")
        await update.message.reply_text("Main menu 👇", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU
    except Exception as e:
        logging.exception(f"[LOGIN] send_code_request failed for {phone}")
        await _cleanup_pending(ctx, phone)
        await status_msg.edit_text(f"❌ Error sending OTP: {_redact(e)}")
        await update.message.reply_text("Main menu 👇", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU


async def got_code(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await _cleanup_pending(ctx)
        return MAIN_MENU

    raw = (update.message.text or "").strip()
    try:
        await update.message.delete()  # OTP chat-এ পড়ে থাকবে না
    except Exception:
        pass
    if re.match(_MENU_BUTTON_REGEX, raw):
        await _cleanup_pending(ctx)
        return await menu_handler(update, ctx)

    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    phone   = ctx.user_data.get("phone")
    client  = pending_clients.get((uid, phone)) if phone else None
    if not client or not ctx.user_data.get("code_hash"):
        await _cleanup_pending(ctx)
        await update.message.reply_text(
            "❌ Session expired. Please try Add Account again.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    code = re.sub(r"\D", "", raw)
    if not (4 <= len(code) <= 8):
        await update.message.reply_text(
            "⚠️ Please send the numeric OTP code (e.g. <code>1 2 3 4 5</code>), or /cancel.",
            parse_mode="HTML"
        )
        return WAIT_CODE

    try:
        if not client.is_connected():
            await client.connect()
        await client.sign_in(
            phone=phone,
            code=code,
            phone_code_hash=ctx.user_data["code_hash"]
        )
    except SessionPasswordNeededError:
        ctx.user_data["2fa_attempts"] = 0
        await update.message.reply_text(
            "🔐  <b>TWO-FACTOR AUTH</b>\n"
            "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            "Your account has 2FA enabled.\n"
            "🛡️ Your password message will be\n"
            "auto-deleted for security.\n\n"
            "Enter your password below 👇 (or /cancel)",
            parse_mode="HTML"
        )
        return WAIT_2FA
    except PhoneCodeInvalidError:
        attempts = ctx.user_data.get("otp_attempts", 0) + 1
        ctx.user_data["otp_attempts"] = attempts
        left = MAX_OTP_ATTEMPTS - attempts
        if left > 0:
            await update.message.reply_text(
                f"❌ Wrong OTP code. Try again ({left} attempt{'s' if left > 1 else ''} left), or /cancel."
            )
            return WAIT_CODE
        await _cleanup_pending(ctx, phone)
        await update.message.reply_text(
            "❌ Too many wrong OTP attempts. Login cancelled.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    except PhoneCodeExpiredError:
        await _cleanup_pending(ctx, phone)
        await update.message.reply_text(
            "❌ OTP code expired. Please tap ➕ Add Account to request a new code.\n"
            "💡 Tip: Next time send the code with spaces (e.g. 1 2 3 4 5).",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    except FloodWaitError as e:
        await _cleanup_pending(ctx, phone)
        await update.message.reply_text(
            f"⏳ Flood wait: please wait {e.seconds} seconds and try again.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    except Exception as e:
        logging.exception(f"[LOGIN] sign_in failed for {phone}")
        await _cleanup_pending(ctx, phone)
        await update.message.reply_text(
            f"❌ Login error: {_redact(e)}",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    return await _save_account(update, ctx, client, phone)


async def got_2fa(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await _cleanup_pending(ctx)
        return MAIN_MENU

    raw = update.message.text or ""
    try:
        await update.message.delete()  # password যাই হোক, আগে delete
    except Exception:
        pass
    if re.match(_MENU_BUTTON_REGEX, raw.strip()):
        await _cleanup_pending(ctx)
        return await menu_handler(update, ctx)

    chat_id  = update.effective_chat.id
    uid      = update.effective_user.id
    phone    = ctx.user_data.get("phone")
    client   = pending_clients.get((uid, phone)) if phone else None
    password = raw

    if not client:
        await _cleanup_pending(ctx)
        await ctx.bot.send_message(
            chat_id,
            "❌ Session expired. Please try Add Account again.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    if not password:
        await ctx.bot.send_message(chat_id, "⚠️ Please enter your 2FA password, or /cancel.")
        return WAIT_2FA

    try:
        if not client.is_connected():
            await client.connect()
        await client.sign_in(password=password)
    except PasswordHashInvalidError:
        attempts = ctx.user_data.get("2fa_attempts", 0) + 1
        ctx.user_data["2fa_attempts"] = attempts
        left = MAX_2FA_ATTEMPTS - attempts
        if left > 0:
            await ctx.bot.send_message(
                chat_id,
                f"❌ Wrong 2FA password. Try again ({left} attempt{'s' if left > 1 else ''} left), or /cancel."
            )
            return WAIT_2FA
        await _cleanup_pending(ctx, phone)
        await ctx.bot.send_message(
            chat_id,
            "❌ Too many wrong 2FA password attempts. Login cancelled.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    except FloodWaitError as e:
        await _cleanup_pending(ctx, phone)
        await ctx.bot.send_message(
            chat_id,
            f"⏳ Flood wait: please wait {e.seconds} seconds and try again.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    except Exception as e:
        logging.exception(f"[LOGIN] 2FA sign_in failed for {phone}")
        await _cleanup_pending(ctx, phone)
        await ctx.bot.send_message(
            chat_id,
            f"❌ 2FA login failed: {_redact(e)}",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    return await _save_account(update, ctx, client, phone)


async def _save_account(update: Update, ctx: ContextTypes.DEFAULT_TYPE, client: TelegramClient, phone: str):
    chat_id = update.effective_chat.id
    uid = update.effective_user.id if update.effective_user else chat_id
    device = ctx.user_data.get("pending_device") or _deterministic_device(phone)

    name = phone
    try:
        me = await client.get_me()
        if me is not None:
            name = f"{me.first_name or ''} {me.last_name or ''}".strip() or phone
    except Exception as e:
        logging.warning(f"[LOGIN] get_me failed for {phone}, using phone as name: {e}")

    session_str = client.session.save() or ""
    pending_clients.pop((uid, phone), None)
    pending_clients.pop(phone, None)
    try:
        await client.disconnect()
    except Exception:
        pass
    for key in ("phone", "code_hash", "otp_attempts", "2fa_attempts", "pending_device", "pending_uid"):
        ctx.user_data.pop(key, None)

    _reclaim_memory(prune_caches=False)

    if len(session_str) < 20:
        await ctx.bot.send_message(
            chat_id,
            "❌ Login succeeded on Telegram, but session string was empty. Please try again.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    entry = {
        "name": name,
        "session": session_str,
        "device": device,
    }
    disk_ok, cloud_ok = await persist_account(phone, entry)
    total_now = len(load_accounts(readonly=True))

    if current_db_mode == "firebase" and cloud_ok:
        sync_line = "  ☁️  Cloud  » ✅ Synced to Firebase"
    elif current_db_mode == "firebase" and disk_ok:
        sync_line = "  ☁️  Cloud  » ⚠️ Firebase write failed (saved locally)"
    elif disk_ok:
        sync_line = "  💾  Saved  » Local JSON"
    else:
        sync_line = "  ⚠️  Note   » Disk+Cloud দুটোই fail — শুধু RAM-এ আছে, restart-এ হারাবে! এখনই Backup নিন"

    await ctx.bot.send_message(
        chat_id,
        f"✅  <b>ACCOUNT SAVED!</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  👤  Name   »  {_h(name)}\n"
        f"  📱  Phone  »  <code>{_h(phone)}</code>\n"
        f"  📲  Device »  {_h(device['device_model'])}\n"
        f"  📊  Total  »  {total_now} Accounts\n"
        f"{sync_line}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [Btn("📤 Download Backup (.json)", callback_data="quick_export", style="primary")]
        ])
    )
    await ctx.bot.send_message(
        chat_id,
        "Ready 👇",
        reply_markup=_kb_for_chat(chat_id, uid)
    )
    return MAIN_MENU


# ─── PAGINATED ACCOUNT LIST & PER-ACCOUNT PROXY MANAGER ───────────────────────
def _build_accounts_page(accs: dict, page: int):
    items = list(accs.items())
    total = len(items)
    total_pages = max(1, (total + ACCOUNTS_PER_PAGE - 1) // ACCOUNTS_PER_PAGE)
    page = max(1, min(page, total_pages))

    start = (page - 1) * ACCOUNTS_PER_PAGE
    slice_items = items[start:start + ACCOUNTS_PER_PAGE]

    lines = [
        f"👥  MY ACCOUNTS  (Page {page}/{total_pages})\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
    ]
    buttons = []
    for idx, (ph, info) in enumerate(slice_items, start=start + 1):
        dev_name = _resolve_device(ph, info)["device_model"]
        proxy_badge = "🌐" if info.get("proxy") else "⚡"
        st = live_state.get(ph)
        live_badge = f" 🟢[{st['sid']}]" if st else ""
        lines.append(
            f"  #{idx}  👤 {_h(info.get('name', ph))}{_h(live_badge)}\n"
            f"       📱 {_h(ph)}\n"
            f"       📲 {_h(dev_name)}  |  {proxy_badge} {_h(_mask_proxy(info.get('proxy')) )}\n"
        )
        short_ph = ph if len(ph) <= 15 else ph[:12] + "…"
        buttons.append([
            Btn(f"🌐 Proxy {short_ph}", callback_data=f"proxy_menu:{ph}", style="primary"),
            Btn("🗑️ Remove", callback_data=f"remove:{ph}", style="danger"),
        ])

    db_tag = "🔥 Firebase" if current_db_mode == "firebase" else "💾 Local"
    lines.append(f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n Total  ›  {total} Accounts  |  {db_tag}")

    if total_pages > 1:
        nav = []
        if page > 1:
            nav.append(Btn("⬅️ Prev", callback_data=f"acc_page:{page - 1}", style="primary"))
        nav.append(Btn(f"📄 {page}/{total_pages}", callback_data="noop"))
        if page < total_pages:
            nav.append(Btn("Next ➡️", callback_data=f"acc_page:{page + 1}", style="primary"))
        buttons.append(nav)

    buttons.append([Btn("🗑️ Remove All Accounts", callback_data="remove_all", style="danger")])
    return "\n".join(lines), InlineKeyboardMarkup(buttons)


async def show_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await update.message.reply_text("⛔ Account list শুধু বটের private chat-এ।")
        return MAIN_MENU
    accs = load_accounts(readonly=True)
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    if not accs:
        await update.message.reply_text("📋 No accounts saved yet.", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU
    text, markup = _build_accounts_page(accs, 1)
    await update.message.reply_text(text, parse_mode="HTML", reply_markup=markup)
    return MAIN_MENU


async def accounts_page_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    try:
        page = int(q.data.split(":", 1)[1])
    except ValueError:
        page = 1
    accs = load_accounts()
    if not accs:
        await q.edit_message_text("📋 No accounts saved yet.")
        return MAIN_MENU
    text, markup = _build_accounts_page(accs, page)
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass
    return MAIN_MENU


async def proxy_menu_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    phone = q.data.split(":", 1)[1]
    accs = load_accounts()
    info = accs.get(phone)
    if not info:
        await q.edit_message_text("⚠️ Account not found.")
        return MAIN_MENU
    current = _mask_proxy(info.get("proxy"))
    buttons = [
        [Btn("✏️ Set / Change Proxy", callback_data=f"proxy_set:{phone}", style="primary")],
    ]
    if info.get("proxy"):
        buttons.append([Btn("🧹 Remove Proxy (Direct)", callback_data=f"proxy_clear:{phone}", style="danger")])
    buttons.append([Btn("⬅️ Back to Accounts", callback_data="acc_page:1")])
    await q.edit_message_text(
        f"🌐  PROXY SETTINGS\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  👤  {_h(info.get('name', phone))}\n"
        f"  📱  {_h(phone)}\n"
        f"  🔗  Current » {_h(current)}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Supported: SOCKS5 / SOCKS4 / HTTP",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(buttons)
    )
    return MAIN_MENU


async def proxy_set_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    phone = q.data.split(":", 1)[1]
    if phone not in load_accounts():
        await q.edit_message_text("⚠️ Account not found.")
        return MAIN_MENU
    ctx.user_data["proxy_target"] = phone
    await q.edit_message_text(
        f"🌐  SET PROXY FOR {phone}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Send proxy in any format below:\n\n"
        f"• socks5://user:pass@ip:port\n"
        f"• socks5://ip:port\n"
        f"• http://user:pass@ip:port\n"
        f"• ip:port:user:pass\n\n"
        f"Send `none` to clear proxy, or /cancel to go back."
    )
    return WAIT_PROXY


async def got_proxy(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    raw = (update.message.text or "").strip()
    if re.match(_MENU_BUTTON_REGEX, raw):
        ctx.user_data.pop("proxy_target", None)
        return await menu_handler(update, ctx)

    phone = ctx.user_data.get("proxy_target")
    if phone and phone in live_state:
        ctx.user_data.pop("proxy_target", None)
        await update.message.reply_text("⚠️ Account এখন live-এ আছে। আগে Leave Live করে তারপর proxy বদলান।",
                                        reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU
    accs = load_accounts()
    if not phone or phone not in accs:
        ctx.user_data.pop("proxy_target", None)
        await update.message.reply_text("⚠️ Account not found.", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU

    try:
        await update.message.delete()
    except Exception:
        pass

    if raw.lower() in ("none", "clear", "remove", "off"):
        accs[phone].pop("proxy", None)
        await persist_account(phone, accs[phone])
        _drop_engine(phone)
        await _drop_client(phone)
        ctx.user_data.pop("proxy_target", None)
        await ctx.bot.send_message(
            chat_id,
            f"✅ Proxy removed for {phone} (Direct connection).",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    try:
        parse_proxy_string(raw)
    except ValueError as e:
        await ctx.bot.send_message(
            chat_id,
            f"❌ {e}\nPlease send a valid proxy or /cancel."
        )
        return WAIT_PROXY

    accs[phone]["proxy"] = raw
    await persist_account(phone, accs[phone])
    _drop_engine(phone)
    await _drop_client(phone)
    ctx.user_data.pop("proxy_target", None)
    await ctx.bot.send_message(
        chat_id,
        f"✅  PROXY SAVED!\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  📱  {phone}\n"
        f"  🌐  {_mask_proxy(raw)}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Client cache reset — new proxy will apply on next connect.",
        reply_markup=_kb_for_chat(chat_id, uid)
    )
    return MAIN_MENU


async def proxy_clear_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    phone = q.data.split(":", 1)[1]
    if phone in live_state:
        await q.edit_message_text("⚠️ Account এখন live-এ আছে। আগে Leave Live করে তারপর proxy বদলান।")
        return MAIN_MENU
    accs = load_accounts()
    if phone not in accs:
        await q.edit_message_text("⚠️ Account not found.")
        return MAIN_MENU
    accs[phone].pop("proxy", None)
    await persist_account(phone, accs[phone])
    _drop_engine(phone)
    await _drop_client(phone)
    await q.edit_message_text(
        f"✅ Proxy removed for {phone}. Account will connect directly.",
        reply_markup=InlineKeyboardMarkup([
            [Btn("⬅️ Back to Accounts", callback_data="acc_page:1")]
        ])
    )
    return MAIN_MENU


# ─── HEALTH CHECKER ───────────────────────────────────────────────────────────
async def check_accounts_handler(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    accs = load_accounts()
    if not accs:
        await update.message.reply_text("📋 No accounts saved to check.", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU

    total = len(accs)
    msg = await update.message.reply_text(
        f"🩺  CHECKING ACCOUNTS...\n"
        f"[{_progress_bar(0, total)}] 0/{total}"
    )

    sem = asyncio.Semaphore(CHECK_CONCURRENCY)
    lock = asyncio.Lock()
    done = 0
    active_list = []
    dead_list = []
    net_err_list = []
    updated_phones = []
    last_edit = 0.0

    async def _check_one(phone: str, info: dict):
        nonlocal done, last_edit
        async with sem:
            was_in_live = phone in live_state
            try:
                client = await asyncio.wait_for(get_client(phone, info), timeout=30)
                me = await asyncio.wait_for(client.get_me(), timeout=30)
                if me is None:
                    raise ConnectionError("get_me returned None (not authorized?)")
                new_name = f"{me.first_name or ''} {me.last_name or ''}".strip() or phone
                async with lock:
                    if info.get("name") != new_name:
                        updated_phones.append((phone, new_name))
                    active_list.append(phone)
            except (AuthKeyUnregisteredError, AuthKeyInvalidError, UserDeactivatedError, UserDeactivatedBanError):
                async with lock:
                    dead_list.append((phone, "Expired / Banned"))
            except RuntimeError as e:
                # Only session-expired/banned RuntimeErrors are dead (M3);
                # proxy/other runtime errors are network-class, kept safe.
                msg_l = str(e).lower()
                async with lock:
                    if "session expired" in msg_l or "banned" in msg_l or "logged out" in msg_l:
                        dead_list.append((phone, str(e).split(": ", 1)[-1]))
                    else:
                        net_err_list.append((phone, _redact(e)[:80]))
            except Exception as e:
                async with lock:
                    net_err_list.append((phone, f"{type(e).__name__}: {e}"))
            finally:
                checker_phones = {m.get("checker_phone") for m in wait_monitors.values()}
                if not was_in_live and phone not in live_state and phone not in checker_phones:
                    await _drop_client(phone)
                async with lock:
                    done += 1
                    if done % 5 == 0:
                        _reclaim_memory(prune_caches=False)
                    now = time.monotonic()
                    if done == total or (now - last_edit) >= 1.8:
                        last_edit = now
                        try:
                            await msg.edit_text(
                                f"🩺  CHECKING ACCOUNTS...\n"
                                f"[{_progress_bar(done, total)}] {done}/{total}\n"
                                f"✅ {len(active_list)}  |  ❌ {len(dead_list)}  |  ⚠️ {len(net_err_list)}"
                            )
                        except Exception:
                            pass

    await asyncio.gather(*(_check_one(ph, inf) for ph, inf in list(accs.items())))
    _reclaim_memory(prune_caches=True)

    if updated_phones:
        async with _state_lock:
            fresh = load_accounts()
            for ph, new_name in updated_phones:
                if ph in fresh:
                    fresh[ph]["name"] = new_name
                    fresh[ph]["updated_at"] = int(time.time())
            save_accounts_local(fresh)
            for ph, _nm in updated_phones:
                if ph in fresh and not await fb_upsert_account(ph, fresh[ph]):
                    _queue_cloud_op({"kind": "upsert", "phone": ph, "info": fresh[ph]})

    dead_phones = [ph for ph, _ in dead_list]
    if dead_phones:
        last_dead_phones[chat_id] = (
            time.time(),
            {ph: hashlib.sha256(str(accs.get(ph, {}).get("session", "")).encode()).hexdigest()[:16]
             for ph in dead_phones},
        )
    else:
        last_dead_phones.pop(chat_id, None)

    lines = [
        "🩺  ACCOUNT HEALTH REPORT",
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
        f"  ✅  Active       »  {len(active_list)}",
        f"  ❌  Dead/Expired »  {len(dead_list)}",
        f"  ⚠️  Net/Proxy    »  {len(net_err_list)}",
        f"  📊  Total        »  {total}",
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
    ]
    if dead_list:
        lines.append("\n❌ Dead Accounts:")
        for ph, reason in dead_list[:10]:
            lines.append(f"• {ph} — {reason}")
        if len(dead_list) > 10:
            lines.append(f"  ...and {len(dead_list) - 10} more")
    if net_err_list:
        lines.append("\n⚠️ Network / Proxy Issues (kept safe):")
        for ph, reason in net_err_list[:5]:
            lines.append(f"• {ph} — {reason[:60]}")

    markup = None
    if dead_phones:
        markup = InlineKeyboardMarkup([
            [Btn(f"🧹 Remove Dead Accounts ({len(dead_phones)})", callback_data="remove_dead", style="danger")]
        ])

    await msg.edit_text("\n".join(lines), reply_markup=markup)
    return MAIN_MENU


async def remove_dead_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    chat_id = q.message.chat_id
    queued = last_dead_phones.pop(chat_id, None)
    if not queued:
        await q.edit_message_text("⚠️ No dead accounts queued. Run 🩺 Check Accounts first.")
        return
    queued_at, fingerprints = queued
    if time.time() - queued_at > 600:
        await q.edit_message_text("⚠️ এই dead list ১০ মিনিটের বেশি পুরানো। আবার 🩺 Check Accounts চালান।")
        return

    accs = load_accounts()
    removed = 0
    cloud_failed = 0
    for ph, fp in fingerprints.items():
        current_fp = hashlib.sha256(str(accs.get(ph, {}).get("session", "")).encode()).hexdigest()[:16]
        if ph in accs and current_fp == fp:
            await _teardown_account(ph, leave_channel=False)
            _disk, cloud_ok = await persist_remove_account(ph)
            if not cloud_ok:
                cloud_failed += 1
            _detach_phone_from_sessions(ph)
            removed += 1
    _sync_resume_state_bg()
    _reclaim_memory(prune_caches=True)
    await q.edit_message_text(
        f"🧹  DEAD ACCOUNTS CLEANED\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🗑️  Removed   »  {removed} accounts\n"
        f"  📊  Remaining »  {len(load_accounts(readonly=True))} accounts\n"
        + (f"  ⚠️  Cloud delete failed for {cloud_failed} (saved locally, will retry)\n" if cloud_failed else "")
        + f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰"
    )


# ─── EXPORT / IMPORT / QUICK BACKUP ───────────────────────────────────────────
async def _send_export_file(chat_id: int, ctx: ContextTypes.DEFAULT_TYPE, user_id: int = None):
    # Export file-এ সব session থাকে = পুরো account takeover. Owner + private chat ছাড়া নয়।
    if not is_owner_user(user_id) or chat_id != user_id:
        await ctx.bot.send_message(
            chat_id,
            "⛔ Export/Backup শুধু Owner-এর private chat-এ পাঠানো হয়। "
            "বটের সাথে private chat-এ গিয়ে আবার চেষ্টা করুন।",
        )
        return
    accs = load_accounts()
    if not accs:
        await ctx.bot.send_message(
            chat_id,
            "📤 No accounts saved yet to export.",
            reply_markup=_kb_for_chat(chat_id, user_id)
        )
        return
    data = json.dumps(accs, indent=2, ensure_ascii=False).encode("utf-8")
    filename = (
        f"live-joiner-accounts-{len(accs)}-"
        f"{datetime.now().strftime('%Y%m%d-%H%M')}.json"
    )
    await ctx.bot.send_document(
        chat_id=chat_id,
        document=io.BytesIO(data),
        filename=filename,
        caption=(
            f"📤 Exported {len(accs)} accounts (including device profiles & proxies).\n"
            "⚠️ Keep this file private — use 📥 Import Accounts to restore anytime."
        ),
    )


async def export_accounts(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    await _send_export_file(update.effective_chat.id, ctx, update.effective_user.id)
    return MAIN_MENU


async def quick_export_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer("📤 Sending backup...")
    await _send_export_file(q.message.chat_id, ctx, q.from_user.id)


async def cmd_backup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return
    await _send_export_file(update.effective_chat.id, ctx, update.effective_user.id)


async def import_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await update.message.reply_text("⛔ Import শুধু বটের private chat-এ করা যাবে (session file group-এ নয়)।")
        return MAIN_MENU
    n = len(load_accounts(readonly=True))
    await update.message.reply_text(
        "📥  IMPORT ACCOUNTS\n"
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  Already saved: {n} accounts\n\n"
        "Send the exported .json file here 👇\n"
        "(Export button theke pawa file)\n\n"
        "Send /cancel to go back."
    )
    return WAIT_IMPORT


async def got_import_file(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        return MAIN_MENU
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    doc = update.message.document if update.message else None
    if not doc:
        raw = (update.message.text or "").strip() if update.message else ""
        if re.match(_MENU_BUTTON_REGEX, raw):
            return await menu_handler(update, ctx)
        await update.message.reply_text(
            "⚠️ Please upload the exported .json file, or /cancel to go back."
        )
        return WAIT_IMPORT
    try:
        if doc.file_size and doc.file_size > 2 * 1024 * 1024:
            raise ValueError("File is larger than the 2 MB import limit")
        if not (doc.file_name or "").lower().endswith(".json"):
            raise ValueError("Please upload a .json file")
        tg_file = await doc.get_file()
        buf = io.BytesIO()
        await tg_file.download_to_memory(buf)
        data = json.loads(buf.getvalue().decode("utf-8"))
        entries, invalid = parse_import_data(data)
    except Exception as e:
        await update.message.reply_text(
            f"❌ Could not read that file: {_redact(e)}\n"
            "Please upload the file exported from the Export button.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    if not entries:
        await update.message.reply_text(
            "⚠️ No valid accounts found in this file.",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU
    async with _state_lock:
        accs = load_accounts()
        added_phones = []
        skipped = 0
        for phone, info in entries.items():
            if phone in live_state:
                skipped += 1
                continue
            if phone in accs and accs[phone].get("session") == info.get("session"):
                skipped += 1
                continue
            info = dict(info)
            info["updated_at"] = int(time.time())
            accs[phone] = info
            added_phones.append(phone)
        cloud_note = ""
        if added_phones:
            save_accounts_local(accs)
            tomb = _load_tombstones()
            for ph in added_phones:
                tomb.pop(ph, None)
            _save_tombstones(tomb)
    for ph in added_phones:
        await _drop_client(ph)  # refreshed session: drop stale client (L9)
        call_engines.pop(ph, None)
    if added_phones and current_db_mode == "firebase" and db_firebase is not None:
        try:
            await fb_sync_all()
            cloud_note = "\n☁️ Synced to Firebase!"
        except Exception as exc:
            cloud_note = f"\n⚠️ Firebase sync failed (saved locally, will retry): {_redact(exc)}"
    await update.message.reply_text(
        "✅  IMPORT DONE\n"
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  ✅  Added          »  {len(added_phones)} accounts\n"
        f"  ⏭️  Already saved  »  {skipped} accounts\n"
        f"  ❌  Invalid        »  {invalid} accounts\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  📊  Total now      »  {len(accs)} accounts{cloud_note}\n\n"
        "Imported accounts can join live right away.",
        reply_markup=_kb_for_chat(chat_id, uid)
    )
    return MAIN_MENU


# ─── MULTI-LIVE JOIN, WAIT-FOR-LIVE, SAVED CHANNELS & AUTO-LEAVE TIMER ────────
async def _prompt_link_with_favorites(send_fn, mode: str, free_cnt: int):
    title = (
        "🎥  <b>JOIN LIVE (MULTI-LIVE SUPPORT)</b>"
        if mode == "join"
        else "🎯  <b>WAIT FOR LIVE (AUTO-JOIN MONITOR)</b>"
    )
    sub = (
        f"Free accounts ready: <b>{free_cnt}</b>"
        if mode == "join"
        else f"Bot will watch the channel &amp; auto-join when live starts!\nFree accounts: <b>{free_cnt}</b>"
    )
    favs = bot_settings.get("saved_channels", [])
    buttons = []
    for idx, item in enumerate(favs[:8]):
        buttons.append([
            Btn(f"⭐ {_short_link_label(item['label'])}", callback_data=f"fav_pick:{idx}", style="primary")
        ])
    buttons.append([Btn("❌ Cancel", callback_data="cancel_join", style="danger")])
    fav_hint = "\nTap a saved channel below OR paste a new link 👇" if favs else "\nSend the live link or username 👇"

    await send_fn(
        f"{title}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"{sub}\n"
        f"{fav_hint}\n\n"
        f"  Public  › <code>@channelname</code>\n"
        f"  Private › <code>t.me/+xxxxxxxx</code>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"Send /cancel to go back.",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(buttons)
    )


async def live_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    if not _is_private(update):
        await update.message.reply_text("⛔ Join Live শুধু বটের private chat-এ।")
        return MAIN_MENU
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    accs = load_accounts()
    if not accs:
        await update.message.reply_text("❌ Please add an account first.", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU

    free_cnt = len(_free_phones(accs))
    if free_cnt == 0:
        await update.message.reply_text(
            f"⚠️ All <b>{len(accs)}</b> accounts are currently busy in <b>{len(live_sessions)}</b> active live(s).\n"
            f"Tap <b>📊 Live Status</b> or <b>🔴 Leave Live</b> to free accounts first.",
            parse_mode="HTML",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    ctx.user_data["link_mode"] = "join"
    ctx.user_data["count_mode"] = "join"
    await _prompt_link_with_favorites(update.message.reply_text, "join", free_cnt)
    return WAIT_LINK


async def fav_quick_join_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    try:
        idx = int(q.data.split(":", 1)[1])
    except ValueError:
        return MAIN_MENU
    favs = bot_settings.get("saved_channels", [])
    if not (0 <= idx < len(favs)):
        await q.edit_message_text("⚠️ Channel not found.")
        return MAIN_MENU
    free_cnt = len(_free_phones())
    if free_cnt == 0:
        await q.edit_message_text("⚠️ No free accounts available. Leave an active live first.")
        return MAIN_MENU
    ctx.user_data["link_mode"] = "join"
    ctx.user_data["count_mode"] = "join"
    ctx.user_data["live_link"] = favs[idx]["link"]
    return await _prompt_count_step(q.message.chat_id, ctx, q.from_user.id, edit_msg=q.message)


async def fav_pick_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    try:
        idx = int(q.data.split(":", 1)[1])
    except ValueError:
        return MAIN_MENU
    favs = bot_settings.get("saved_channels", [])
    if not (0 <= idx < len(favs)):
        await q.edit_message_text("⚠️ Saved channel not found.")
        return MAIN_MENU
    ctx.user_data["live_link"] = favs[idx]["link"]
    mode = ctx.user_data.get("link_mode", "join")
    ctx.user_data["count_mode"] = mode
    return await _prompt_count_step(q.message.chat_id, ctx, q.from_user.id, edit_msg=q.message)


async def got_link(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    link = (update.message.text or "").strip()
    if re.match(_MENU_BUTTON_REGEX, link):
        return await menu_handler(update, ctx)
    _link_ok = bool(
        re.fullmatch(r"@[A-Za-z0-9_]{4,64}", link)
        or re.fullmatch(r"(https?://)?(t\.me|telegram\.me)/[A-Za-z0-9_]{4,64}/?", link)
        or re.fullmatch(r"(https?://)?(t\.me|telegram\.me)/(\+[A-Za-z0-9_\-]{8,}|joinchat/[A-Za-z0-9_\-]{8,})/?", link)
    )
    if len(link) > 512 or not _link_ok:
        await update.message.reply_text("⚠️ Send a valid public @username or Telegram invite/link, or /cancel.")
        return WAIT_LINK

    mode = ctx.user_data.get("link_mode", "join")
    if mode == "fav":
        favs = bot_settings.setdefault("saved_channels", [])
        if any(x["link"] == link for x in favs):
            await update.message.reply_text("⭐ This channel is already in your Saved Channels.")
        elif len(favs) >= MAX_SAVED_CHANNELS:
            await update.message.reply_text(f"⚠️ Maximum {MAX_SAVED_CHANNELS} saved channels reached.")
        else:
            favs.append({"link": link, "label": _short_link_label(link)})
            await persist_config()
            await update.message.reply_text(f"✅ Saved <code>{_h(link)}</code> to Favorites!", parse_mode="HTML")
        text, markup = _build_favorites_panel()
        await update.message.reply_text(text, parse_mode="HTML", reply_markup=markup)
        return MAIN_MENU

    ctx.user_data["live_link"] = link
    ctx.user_data["count_mode"] = mode
    return await _prompt_count_step(update.effective_chat.id, ctx, update.effective_user.id)


async def _prompt_count_step(chat_id: int, ctx: ContextTypes.DEFAULT_TYPE, user_id: int, edit_msg=None):
    mode = ctx.user_data.get("count_mode", "join")
    accs = load_accounts()
    free_cnt = len(_free_phones(accs))
    if free_cnt == 0:
        msg_txt = "⚠️ No free accounts available right now."
        if edit_msg:
            await edit_msg.edit_text(msg_txt)
        else:
            await ctx.bot.send_message(chat_id, msg_txt, reply_markup=_kb_for_chat(chat_id, user_id))
        return MAIN_MENU

    link = ctx.user_data.get("live_link", "")
    if mode == "add_more":
        sid = ctx.user_data.get("add_more_sid", "")
        sess = live_sessions.get(sid)
        if not sess:
            if edit_msg:
                await edit_msg.edit_text("⚠️ That live session is no longer active.")
            return MAIN_MENU
        link = sess["link"]

    if free_cnt == 1:
        ctx.user_data["join_count"] = 1
        if mode == "add_more":
            if edit_msg:
                try:
                    await edit_msg.edit_text("⏳ Adding 1 account to live...")
                except Exception:
                    pass
            return await _do_add_more(chat_id, ctx, user_id)
        return await _prompt_timer_step(chat_id, ctx, user_id, edit_msg=edit_msg)

    action_word = "Add All Free" if mode == "add_more" else ("Monitor All" if mode == "wait" else "Join All Free")
    buttons = [[Btn(f"🚀 {action_word} ({free_cnt} Accounts)", callback_data=f"join_cnt:{free_cnt}", style="success")]]
    presets = [n for n in (5, 10, 20, 30, 50) if n < free_cnt]
    if presets:
        buttons.append([Btn(f"👥 {n}", callback_data=f"join_cnt:{n}", style="primary") for n in presets[:4]])
    buttons.append([Btn("❌ Cancel", callback_data="cancel_join", style="danger")])

    header = "➕  <b>ADD MORE ACCOUNTS</b>" if mode == "add_more" else "👥  <b>SELECT ACCOUNT COUNT</b>"
    txt = (
        f"{header}\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🔗  Target » <code>{_h(link)}</code>\n"
        f"  ✅  Free   » <b>{free_cnt}</b> / {len(accs)} accounts\n\n"
        f"Tap a button below OR type any number (1 - {free_cnt}):"
    )
    if edit_msg:
        await edit_msg.edit_text(txt, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(buttons))
    else:
        await ctx.bot.send_message(chat_id, txt, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(buttons))
    return WAIT_COUNT


async def got_count_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    mode = ctx.user_data.get("count_mode", "join")
    free_cnt = len(_free_phones())
    if free_cnt == 0:
        await q.edit_message_text("⚠️ No free accounts available.")
        return MAIN_MENU
    try:
        n = max(1, min(int(q.data.split(":", 1)[1]), free_cnt))
    except ValueError:
        n = free_cnt
    ctx.user_data["join_count"] = n

    if mode == "add_more":
        try:
            await q.edit_message_text(f"⏳ Adding {n} more account(s) to live...")
        except Exception:
            pass
        return await _do_add_more(q.message.chat_id, ctx, q.from_user.id)

    return await _prompt_timer_step(q.message.chat_id, ctx, q.from_user.id, edit_msg=q.message)


async def got_count(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    raw = (update.message.text or "").strip()
    if re.match(_MENU_BUTTON_REGEX, raw):
        return await menu_handler(update, ctx)
    free_cnt = len(_free_phones())
    try:
        n = int(raw)
        if not 1 <= n <= free_cnt:
            raise ValueError
    except ValueError:
        await update.message.reply_text(f"⚠️ Please enter a valid number (1 - {free_cnt}) or /cancel.")
        return WAIT_COUNT
    ctx.user_data["join_count"] = n
    if ctx.user_data.get("count_mode") == "add_more":
        return await _do_add_more(update.effective_chat.id, ctx, update.effective_user.id)
    return await _prompt_timer_step(update.effective_chat.id, ctx, update.effective_user.id)


async def _prompt_timer_step(chat_id: int, ctx: ContextTypes.DEFAULT_TYPE, user_id: int, edit_msg=None):
    link = ctx.user_data.get("live_link", "")
    n = ctx.user_data.get("join_count", 1)
    mode = ctx.user_data.get("count_mode", "join")
    action_txt = "Start Monitor" if mode == "wait" else "Join Live"

    buttons = [
        [
            Btn("⏱️ 30 Min", callback_data="join_tmr:30", style="primary"),
            Btn("⏱️ 1 Hour", callback_data="join_tmr:60", style="primary"),
        ],
        [
            Btn("⏱️ 2 Hours", callback_data="join_tmr:120", style="primary"),
            Btn("♾️ Unlimited", callback_data="join_tmr:0", style="success"),
        ],
        [Btn("❌ Cancel", callback_data="cancel_join", style="danger")],
    ]
    rate_str = _format_join_rate()
    eta_s = _estimate_join_seconds(n)
    txt = (
        f"⏱️  <b>AUTO-LEAVE TIMER</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🔗  Target   » <code>{_h(link)}</code>\n"
        f"  👥  Accounts » <b>{n}</b>\n"
        f"  🚀  Rate     » <b>{rate_str}</b> (~{eta_s}s)\n\n"
        f"Choose auto-leave duration to {action_txt}\n"
        f"(Or type custom minutes, e.g. <code>45</code>):"
    )
    if edit_msg:
        await edit_msg.edit_text(txt, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(buttons))
    else:
        await ctx.bot.send_message(chat_id, txt, parse_mode="HTML", reply_markup=InlineKeyboardMarkup(buttons))
    return WAIT_TIMER


async def got_timer_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    try:
        mins = min(1440, max(0, int(q.data.split(":", 1)[1])))
    except ValueError:
        mins = 0
    try:
        await q.edit_message_text(f"✅ Timer set: {_format_timer_label(mins)}")
    except Exception:
        pass
    return await _launch_join_or_wait(q.message.chat_id, ctx, q.from_user.id, mins)


async def got_timer_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    raw = (update.message.text or "").strip()
    if re.match(_MENU_BUTTON_REGEX, raw):
        return await menu_handler(update, ctx)
    try:
        mins = int(raw)
        if not 0 <= mins <= 1440:
            raise ValueError
    except ValueError:
        await update.message.reply_text("⚠️ Enter minutes between 0 (Unlimited) and 1440, or tap a button.")
        return WAIT_TIMER
    return await _launch_join_or_wait(update.effective_chat.id, ctx, update.effective_user.id, mins)


async def _launch_join_or_wait(chat_id: int, ctx: ContextTypes.DEFAULT_TYPE, user_id: int, timer_mins: int):
    link = ctx.user_data.get("live_link")
    count = ctx.user_data.get("join_count", 1)
    mode = ctx.user_data.get("count_mode", "join")
    if not link:
        await ctx.bot.send_message(chat_id, "⚠️ Link expired. Please start again.", reply_markup=_kb_for_chat(chat_id, user_id))
        return MAIN_MENU

    if mode == "wait":
        return await _start_wait_monitor(chat_id, ctx, user_id, link, count, timer_mins)

    # Background-এ join: নাহলে join শেষ না হওয়া পর্যন্ত বট কোনো update নেবে না
    _spawn_bg(_do_join_session(chat_id, ctx.bot, user_id, link, count, timer_mins=timer_mins))
    return MAIN_MENU


async def cancel_join_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    for k in ("live_link", "join_count", "link_mode", "count_mode", "add_more_sid"):
        ctx.user_data.pop(k, None)
    try:
        await q.edit_message_text("❌ Cancelled.")
    except Exception:
        pass
    return MAIN_MENU


# ─── WAIT FOR LIVE MONITOR ────────────────────────────────────────────────────
def _build_wait_menu(chat_id: int):
    mons = [m for m in wait_monitors.values() if m["chat_id"] == chat_id]
    buttons = [[Btn("➕ New Wait Monitor", callback_data="wait_new", style="success")]]
    if not mons:
        text = (
            "🎯  <b>WAIT FOR LIVE MONITORS</b>\n"
            "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            "No active monitors.\n\n"
            "Add a channel link — as soon as the host starts live, "
            "the bot will automatically join your accounts!"
        )
    else:
        lines = [
            "🎯  <b>ACTIVE WAIT MONITORS</b>",
            "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
        ]
        for m in mons[:10]:
            up = _format_duration(time.monotonic() - m["started_at"])
            lines.append(
                f"  • <b>[{m['wid']}]</b> <code>{_h(m['link'])}</code>\n"
                f"    👥 {m['count']} accs | {_format_timer_label(m['timer_mins'])} | 🔎 {m['checks']} checks ({up})"
            )
            buttons.append([Btn(f"🛑 Stop [{m['wid']}] {_short_link_label(m['link'])}", callback_data=f"wait_stop:{m['wid']}", style="danger")])
        lines.append("▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰")
        text = "\n".join(lines)
        buttons.append([Btn("🔄 Refresh", callback_data="wait_refresh", style="primary")])

    buttons.append([Btn("❌ Close", callback_data="close_panel")])
    return text, InlineKeyboardMarkup(buttons)


async def wait_live_menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    text, markup = _build_wait_menu(update.effective_chat.id)
    await update.message.reply_text(text, parse_mode="HTML", reply_markup=markup)
    return MAIN_MENU


async def wait_new_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    accs = load_accounts()
    if not accs:
        await q.edit_message_text("❌ Please add an account first.")
        return MAIN_MENU
    free_cnt = len(_free_phones(accs))
    if free_cnt == 0:
        await q.edit_message_text("⚠️ No free accounts available right now.")
        return MAIN_MENU
    ctx.user_data["link_mode"] = "wait"
    ctx.user_data["count_mode"] = "wait"
    await _prompt_link_with_favorites(q.edit_message_text, "wait", free_cnt)
    return WAIT_LINK


async def wait_refresh_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer("🔄 Refreshed")
    text, markup = _build_wait_menu(q.message.chat_id)
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass


async def wait_stop_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    wid = q.data.split(":", 1)[1]
    mon = wait_monitors.get(wid)
    if mon and not _can_control(q.from_user.id, mon.get("chat_id"), mon.get("user_id")):
        await q.answer("⛔ This monitor belongs to another admin.", show_alert=True)
        return
    mon = wait_monitors.pop(wid, None)
    if mon and mon.get("task") and not mon["task"].done():
        mon["task"].cancel()
    await q.answer("🛑 Monitor stopped")
    text, markup = _build_wait_menu(q.message.chat_id)
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass


async def _resolve_for_check(client: TelegramClient, link: str):
    """Resolve without joining the channel on every poll (M9).
    Public: get_entity only. Invite: check first; import only if not a member yet."""
    if "t.me/+" in link or "telegram.me/+" in link or "joinchat/" in link:
        invite_hash = (
            link.split("/+")[-1] if "/+" in link else link.split("joinchat/")[-1]
        ).strip().split("?")[0].strip("/")
        check = await client(CheckChatInviteRequest(invite_hash))
        if hasattr(check, "chat"):
            return check.chat
        result = await client(ImportChatInviteRequest(invite_hash))
        return result.chats[0] if result.chats else None
    username = (
        link.replace("https://", "").replace("http://", "")
        .replace("telegram.me/", "").replace("t.me/", "")
        .replace("@", "").strip().split("/")[0].split("?")[0]
    )
    return await client.get_entity(username)


async def _wait_monitor_loop(mon: dict, bot):
    wid = mon["wid"]
    chat_id = mon["chat_id"]
    user_id = mon["user_id"]
    link = mon["link"]
    count = mon["count"]
    timer_mins = mon["timer_mins"]

    checker_phone = None
    try:
        while wid in wait_monitors:
            accs = load_accounts()
            if not accs:
                await bot.send_message(chat_id, f"⚠️ Wait monitor [{wid}] stopped: no accounts saved.")
                break

            if not checker_phone or checker_phone not in accs:
                free = _free_phones(accs)
                checker_phone = free[0] if free else None
                mon["checker_phone"] = checker_phone
                if checker_phone:
                    _reserved_phones.add(checker_phone)
            if not checker_phone:
                await asyncio.sleep(WAIT_CHECK_INTERVAL)
                continue

            try:
                client = await asyncio.wait_for(get_client(checker_phone, accs[checker_phone]), timeout=45)
                entity = await asyncio.wait_for(_resolve_for_check(client, link), timeout=30)
                mon["checks"] += 1
                if entity is not None:
                    call = await asyncio.wait_for(_fetch_active_call(client, entity), timeout=30)
                    if call is not None:
                        wait_monitors.pop(wid, None)
                        await bot.send_message(
                            chat_id,
                            f"🎯 <b>LIVE DETECTED!</b> [{wid}]\n"
                            f"🔗 <code>{_h(link)}</code>\n"
                            f"🚀 Auto-joining <b>{count}</b> account(s) now...",
                            parse_mode="HTML"
                        )
                        await _do_join_session(chat_id, bot, user_id, link, count, timer_mins=timer_mins)
                        return
            except RuntimeError:
                await _drop_client(checker_phone)
                _reserved_phones.discard(checker_phone)
                checker_phone = None
                mon["checker_phone"] = None
            except Exception as e:
                logging.debug("[WAIT:%s] poll error: %s", wid, _redact(e))

            await asyncio.sleep(WAIT_CHECK_INTERVAL)
    except asyncio.CancelledError:
        raise
    finally:
        wait_monitors.pop(wid, None)
        if checker_phone:
            _reserved_phones.discard(checker_phone)
            if checker_phone not in live_state:
                await _drop_client(checker_phone)


async def _start_wait_monitor(chat_id: int, ctx: ContextTypes.DEFAULT_TYPE, user_id: int, link: str, count: int, timer_mins: int):
    mine = [m for m in wait_monitors.values() if m["chat_id"] == chat_id]
    if len(mine) >= 10:
        await ctx.bot.send_message(chat_id, "⚠️ সর্বোচ্চ ১০টা wait monitor একসাথে চলতে পারে। আগে একটা stop করুন।")
        return MAIN_MENU
    if any(m["link"] == link for m in wait_monitors.values()):
        await ctx.bot.send_message(chat_id, "⚠️ এই link-এর জন্য ইতিমধ্যে একটা wait monitor চলছে।")
        return MAIN_MENU
    wid = _next_wid()
    mon = {
        "wid": wid,
        "chat_id": chat_id,
        "user_id": user_id,
        "link": link,
        "count": count,
        "timer_mins": timer_mins,
        "started_at": time.monotonic(),
        "checks": 0,
        "task": None,
    }
    wait_monitors[wid] = mon
    mon["task"] = asyncio.create_task(_wait_monitor_loop(mon, ctx.bot))
    await ctx.bot.send_message(
        chat_id,
        f"🎯  <b>WAIT MONITOR STARTED [{wid}]</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🔗  Target   » <code>{_h(link)}</code>\n"
        f"  👥  Accounts » <b>{count}</b>\n"
        f"  ⏱️  Timer    » {_format_timer_label(timer_mins)}\n"
        f"  🔎  Interval » Every {int(WAIT_CHECK_INTERVAL)}s\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"As soon as live starts, accounts will join automatically!",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup([
            [Btn(f"🛑 Stop Monitor [{wid}]", callback_data=f"wait_stop:{wid}", style="danger")]
        ])
    )
    return MAIN_MENU


# ─── CORE JOIN ENGINE (MAX-RAM OPTIMIZED: SLIM STATE + MICRO-TRIM) ────────────
def _compact_input_entity(entity):
    """Strip bloated Channel/Chat TLObject down to a tiny InputChannel or int ID."""
    if isinstance(entity, Channel):
        return InputChannel(entity.id, getattr(entity, "access_hash", 0) or 0), True, entity.id
    return int(entity.id), False, int(entity.id)


async def _fetch_active_call(client: TelegramClient, entity):
    try:
        if isinstance(entity, Channel):
            full = await client(GetFullChannelRequest(entity))
        else:
            full = await client(GetFullChatRequest(entity.id))
        return getattr(full.full_chat, "call", None)
    except Exception:
        try:
            full = await client(GetFullChatRequest(entity.id))
            return getattr(full.full_chat, "call", None)
        except Exception:
            return None


async def _session_timer_loop(sid: str, delay_secs: float, bot):
    try:
        await asyncio.sleep(max(1.0, delay_secs))
        sess = live_sessions.get(sid)
        if not sess:
            return
        chat_id = sess["owner_chat_id"]
        link = sess["link"]
        left = await _do_leave_session(sid)
        ram = _process_ram_mb()
        ram_line = f"\n🧠 Bot RAM: {ram} MB" if ram else ""
        try:
            await bot.send_message(
                chat_id,
                f"⏱️  <b>AUTO-LEAVE TIMER FINISHED [{sid}]</b>\n"
                f"🔗 <code>{_h(link)}</code>\n"
                f"👋 Left <b>{max(0, left)}</b> account(s) cleanly.{ram_line}",
                parse_mode="HTML",
                reply_markup=_kb_for_chat(chat_id)
            )
        except Exception:
            pass
    except asyncio.CancelledError:
        raise


def _schedule_session_timer(sid: str, secs: float, bot):
    sess = live_sessions.get(sid)
    if not sess:
        return
    old_t = sess.get("timer_task")
    if old_t and not old_t.done():
        old_t.cancel()
    sess["expires_at"] = time.monotonic() + secs
    sess["expires_at_epoch"] = time.time() + secs
    sess["timer_task"] = asyncio.create_task(_session_timer_loop(sid, secs, bot))


async def _join_phones_into_session(
    bot,
    chat_id: int,
    sid: str,
    link: str,
    phones: list,
    accs: dict,
    progress_title: str,
):
    """Join free phones in paced waves (`join_batch_size` every `join_interval_sec`)."""
    _ensure_pytgcalls()
    batch_size, interval_sec = _get_join_rate()
    rate_str = _format_join_rate(batch_size, interval_sec)
    # Cap simultaneous in-flight handshakes so slow networks can't flood CPU/RAM
    max_inflight = max(batch_size, min(12, batch_size * 4))
    trim_every = max(2, min(6, batch_size * 2))
    attach_remute = bool(bot_settings.get("auto_remute", False))

    msg = await bot.send_message(
        chat_id,
        f"{progress_title}\n"
        f"[{_progress_bar(0, len(phones))}] 0/{len(phones)}\n"
        f"✅ 0  |  ❌ 0  |  ⏱️ {rate_str}"
    )

    sem = asyncio.Semaphore(max_inflight)
    lock = asyncio.Lock()
    joined = []
    calls_map = {}
    errors = []
    done = 0
    last_edit = 0.0


    async def _join_one(phone: str):
        nonlocal done, last_edit
        info = accs.get(phone)
        if not info:
            return
        async with sem:
            try:
                client = await get_client(phone, info)
                entity = await _resolve_and_join(client, link)
                if entity is None:
                    await _drop_client(phone)
                    async with lock:
                        errors.append(f"{phone}: Could not resolve link/invite")
                    return

                call = await _fetch_active_call(client, entity)
                if call is None:
                    await _drop_client(phone)
                    async with lock:
                        errors.append("No active live/voice chat found — start the live first")
                    return

                me = await client.get_me()
                me_id = int(me.id)
                me_hash = int(getattr(me, "access_hash", 0) or 0)
                input_entity, is_channel, raw_entity_id = _compact_input_entity(entity)
                vchat = get_peer_id(entity)
                # Drop references to heavy TLObjects immediately
                del me, entity

                engine = await _get_engine(phone, client)
                await _engine_join_listener(phone, engine, vchat, call, me_id, me_hash, client)

                for old_h in live_handlers.pop(phone, []):
                    try:
                        client.remove_event_handler(old_h)
                    except Exception:
                        pass

                if attach_remute:
                    handler = _make_remute_handler(client, call, me_id, phone)
                    client.add_event_handler(handler, events.Raw(UpdateGroupCallParticipants))
                    live_handlers.setdefault(phone, []).append(handler)

                live_state[phone] = {
                    "sid": sid,
                    "engine": engine,
                    "chat_id": vchat,
                    "call": call,
                    "input_entity": input_entity,
                    "is_channel": is_channel,
                    "raw_entity_id": raw_entity_id,
                    "client": client,
                    "me_id": me_id,
                    "me_hash": me_hash,
                    "link": link,
                    "owner_chat_id": chat_id,
                    "rejoins": 0,
                    "fails": 0,
                    "status": "ACTIVE",
                }

                async with lock:
                    calls_map[phone] = call
                    joined.append(phone)
                logging.info(f"[{sid}][{phone}] ✅ Joined live (max-RAM listener)")
            except Exception as e:
                _drop_engine(phone)
                await _drop_client(phone)
                if NoActiveGroupCall is not None and isinstance(e, NoActiveGroupCall):
                    async with lock:
                        errors.append(f"{phone}: No active live call found")
                elif MTProtoClientNotConnected is not None and isinstance(e, MTProtoClientNotConnected):
                    async with lock:
                        errors.append(f"{phone}: MTProto disconnected — reset, please retry")
                else:
                    logging.exception(f"[{sid}][{phone}] Live join failed")
                    async with lock:
                        errors.append(f"{phone}: {type(e).__name__}: {e}")
            finally:
                async with lock:
                    done += 1
                    if done % trim_every == 0:
                        _reclaim_memory(prune_caches=True)
                    now = time.monotonic()
                    if done < len(phones) and (now - last_edit) >= 2.0:
                        last_edit = now
                        ram_now = _process_ram_mb()
                        try:
                            await msg.edit_text(
                                f"{progress_title}\n"
                                f"[{_progress_bar(done, len(phones))}] {done}/{len(phones)}\n"
                                f"✅ {len(joined)}  |  ❌ {done - len(joined)}  |  🧠 {ram_now} MB"
                            )
                        except Exception:
                            pass

    # Paced wave dispatcher: launch `batch_size` accounts every `interval_sec` seconds
    batches = [phones[i:i + batch_size] for i in range(0, len(phones), batch_size)]
    tasks = []
    start_t = time.monotonic()

    for b_idx, batch in enumerate(batches):
        if b_idx > 0:
            target_t = start_t + (b_idx * interval_sec)
            while True:
                rem = target_t - time.monotonic()
                if rem <= 0:
                    break
                await asyncio.sleep(min(rem, 0.5))
        for ph in batch:
            async def _join_timed(phone=ph):
                try:
                    await asyncio.wait_for(_join_one(phone), timeout=120)
                except (asyncio.TimeoutError, TimeoutError):
                    _drop_engine(phone)
                    await _drop_client(phone)
                    live_state.pop(phone, None)
                    async with lock:
                        if phone not in joined:
                            errors.append(f"{phone}: Join timed out (120s) — network/proxy too slow")
            tasks.append(asyncio.create_task(_join_timed()))

    if tasks:
        await asyncio.gather(*tasks, return_exceptions=True)

    _reclaim_memory(prune_caches=True)
    return msg, joined, calls_map, errors


async def _do_join_session(
    chat_id: int,
    bot,
    user_id: int,
    link: str,
    count: int,
    timer_mins: int = 0,
    remaining_secs: float = None,
    is_resume: bool = False,
):
    try:
        _ensure_pytgcalls()
    except Exception as e:
        await bot.send_message(
            chat_id,
            f"❌ <b>Could not load PyTgCalls engine:</b>\n<code>{_h(e)}</code>",
            parse_mode="HTML",
            reply_markup=_kb_for_chat(chat_id, user_id)
        )
        return None

    count = max(0, int(count))
    accs = load_accounts()
    free = _free_phones(accs)
    phones = free[:count]
    if not phones:
        await bot.send_message(
            chat_id,
            "⚠️ No free accounts available to join.",
            reply_markup=_kb_for_chat(chat_id, user_id)
        )
        return None

    sid = _next_sid()
    rate_label = _format_join_rate()
    prefix = f"🔁  AUTO-RESUMING LIVE [{sid}]..." if is_resume else f"🚀  JOINING LIVE [{sid}] ({rate_label})..."
    _reserved_phones.update(phones)
    # Join শুরুর আগেই session entry: মাঝপথে fail হলেও orphan account থাকবে না
    live_sessions[sid] = {
        "sid": sid, "owner_chat_id": chat_id, "owner_user_id": user_id, "link": link,
        "phones": [], "calls": {}, "started_at": time.monotonic(), "joining": True,
        "timer_mins": timer_mins, "expires_at": None,
        "expires_at_epoch": None, "timer_task": None,
    }
    try:
        msg, joined, calls_map, errors = await _join_phones_into_session(
            bot, chat_id, sid, link, phones, accs, prefix
        )
    except Exception:
        live_sessions.pop(sid, None)
        for ph in phones:
            if ph in live_state and live_state[ph].get("sid") == sid:
                await _teardown_account(ph, leave_channel=False)
        raise
    finally:
        _reserved_phones.difference_update(phones)

    if not joined:
        live_sessions.pop(sid, None)
        _reclaim_memory(prune_caches=True)
        detail = "\n".join(f"• {x}" for x in list(dict.fromkeys(errors))[:10]) or "• Unknown reason"
        await msg.edit_text(f"❌ Failed to join [{sid}].\n\n🔎 Reason:\n" + detail)
        await bot.send_message(chat_id, "Main menu 👇", reply_markup=_kb_for_chat(chat_id, user_id))
        return None

    live_sessions[sid]["phones"] = joined
    live_sessions[sid]["calls"] = calls_map
    live_sessions[sid]["joining"] = False

    if remaining_secs is not None and remaining_secs > 5:
        _schedule_session_timer(sid, remaining_secs, bot)
    elif timer_mins > 0:
        _schedule_session_timer(sid, timer_mins * 60.0, bot)

    _ensure_global_watchdog()
    _sync_resume_state_bg()

    ram = _process_ram_mb()
    per_acc = ""
    if ram > 0 and _base_ram_mb > 0 and len(live_state) > 0:
        avg = max(0.0, (ram - _base_ram_mb) / len(live_state))
        per_acc = f" (~{avg:.1f} MB/acc)"
    ram_line = f"  🧠  Bot RAM  »   {ram} MB{per_acc}\n" if ram else ""
    is_fav = any(x["link"] == link for x in bot_settings.get("saved_channels", []))

    inline_rows = [
        [
            Btn("➕ Add More", callback_data=f"add_more:{sid}", style="success"),
            Btn("🔴 Leave Live", callback_data=f"leave_sid:{sid}", style="danger"),
        ]
    ]
    if not is_fav:
        inline_rows.append([Btn("⭐ Save Channel to Favorites", callback_data=f"fav_save:{sid}", style="primary")])

    await msg.edit_text(
        f"🟢  LIVE ACTIVE [{sid}]\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🔗  Target   »   {link}\n"
        f"  ✅  Joined   »   {len(joined)} accounts\n"
        f"  ❌  Failed   »   {len(phones) - len(joined)} accounts\n"
        f"  ⏱️  Timer    »   {_format_timer_label(timer_mins)}\n"
        f"  🎧  Mode     »   Max-RAM Listener (Muted)\n"
        f"{ram_line}"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰"
        f"",
        reply_markup=InlineKeyboardMarkup(inline_rows)
    )
    await bot.send_message(
        chat_id,
        f"✅ Live [{sid}] is running! ({len(live_sessions)} active live total) 👇",
        reply_markup=_kb_for_chat(chat_id, user_id)
    )
    if len(phones) > len(joined) and errors:
        uniq = list(dict.fromkeys(errors))[:4]
        await bot.send_message(
            chat_id,
            f"⚠️ [{sid}] Failed accounts:\n" + "\n".join(f"• {x}" for x in uniq)
        )
    return sid


async def add_more_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return MAIN_MENU
    await q.answer()
    sid = q.data.split(":", 1)[1]
    sess = live_sessions.get(sid)
    if not sess:
        await q.edit_message_text("⚠️ That live session is no longer active.")
        return MAIN_MENU
    if not _can_control(q.from_user.id, sess.get("owner_chat_id"), sess.get("owner_user_id")):
        await q.answer("⛔ This session belongs to another admin.", show_alert=True)
        return MAIN_MENU
    if not _free_phones():
        await q.answer("⚠️ All accounts are already in live!", show_alert=True)
        return MAIN_MENU
    ctx.user_data["count_mode"] = "add_more"
    ctx.user_data["add_more_sid"] = sid
    return await _prompt_count_step(q.message.chat_id, ctx, q.from_user.id, edit_msg=q.message)


async def _do_add_more(chat_id: int, ctx: ContextTypes.DEFAULT_TYPE, user_id: int):
    sid = ctx.user_data.pop("add_more_sid", None)
    count = ctx.user_data.get("join_count", 1)
    sess = live_sessions.get(sid)
    if not sess:
        await ctx.bot.send_message(chat_id, "⚠️ That live session ended.", reply_markup=_kb_for_chat(chat_id, user_id))
        return MAIN_MENU

    accs = load_accounts()
    phones = _free_phones(accs)[:max(0, int(count))]
    if not phones:
        await ctx.bot.send_message(chat_id, "⚠️ No free accounts left.", reply_markup=_kb_for_chat(chat_id, user_id))
        return MAIN_MENU

    _reserved_phones.update(phones)
    sess["joining"] = True
    try:
        msg, joined, calls_map, errors = await _join_phones_into_session(
            ctx.bot, chat_id, sid, sess["link"], phones, accs, f"➕  ADDING TO LIVE [{sid}]..."
        )
    finally:
        sess["joining"] = False
        _reserved_phones.difference_update(phones)

    if joined:
        sess["phones"].extend(joined)
        sess["calls"].update(calls_map)
        _sync_resume_state_bg()

    ram = _process_ram_mb()
    await msg.edit_text(
        f"✅  ADDED TO LIVE [{sid}]\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  ➕  Added     »  {len(joined)} accounts\n"
        f"  ❌  Failed    »  {len(phones) - len(joined)} accounts\n"
        f"  👥  Total Now »  {len(sess['phones'])} accounts\n"
        f"  🧠  Bot RAM   »  {ram} MB\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰"
    )
    return MAIN_MENU


async def _resolve_and_join(client: TelegramClient, link: str):
    try:
        if "t.me/+" in link or "telegram.me/+" in link or "joinchat/" in link:
            invite_hash = (
                link.split("/+")[-1] if "/+" in link
                else link.split("joinchat/")[-1]
            ).strip().split("?")[0].strip("/")
            try:
                check = await client(CheckChatInviteRequest(invite_hash))
                if hasattr(check, "chat"):
                    return check.chat
                result = await client(ImportChatInviteRequest(invite_hash))
                return result.chats[0] if result.chats else None
            except Exception:
                result = await client(ImportChatInviteRequest(invite_hash))
                return result.chats[0] if result.chats else None
        else:
            username = (
                link.replace("https://", "").replace("http://", "")
                .replace("telegram.me/", "").replace("t.me/", "")
                .replace("@", "").strip().split("/")[0].split("?")[0]
            )
            entity = await client.get_entity(username)
            try:
                await client(JoinChannelRequest(entity))
            except Exception:
                pass
            return entity
    except Exception as e:
        logging.error("[RESOLVE] link resolve failed: %s", e)
        return None


def _make_remute_handler(client: TelegramClient, call, me_id: int, phone: str = None):
    async def handler(ev):
        for p in ev.participants:
            uid = getattr(p.peer, "user_id", None)
            if uid != me_id:
                continue
            if getattr(p, "left", False):
                logging.warning(f"[KICKED] {phone} left live → watchdog will rejoin")
                continue
            if not p.muted:
                now = time.monotonic()
                if now - _last_mute_at.get(me_id, 0) < 60:
                    continue
                _last_mute_at[me_id] = now
                try:
                    await client(EditGroupCallParticipantRequest(
                        call=call, participant=InputPeerSelf(), muted=True,
                    ))
                except Exception as ex:
                    logging.warning(f"[AUTO-MUTE] Failed for {me_id}: {ex}")
    return handler


def _drop_engine(phone: str):
    eng = call_engines.pop(phone, None)
    if eng is not None:
        stop = getattr(eng, "stop", None)
        if stop is not None:
            try:
                result = stop()
                if asyncio.iscoroutine(result):
                    _spawn_bg(result)
            except Exception:
                pass


async def _get_engine(phone: str, client: TelegramClient):
    _ensure_pytgcalls()
    eng = call_engines.get(phone)
    if eng is not None:
        bound = getattr(eng, "mtproto_client", None)
        if bound is not client or not client.is_connected():
            _drop_engine(phone)
            eng = None
    if eng is None:
        kwargs = {"workers": 1}
        if _pytgcalls_supports_cache_dur:
            kwargs["cache_duration"] = 0
        eng = PyTgCalls(client, **kwargs)
        call_engines[phone] = eng
    if not getattr(eng, "_is_running", False):
        await eng.start()
    return eng


async def _engine_join_listener(
    phone: str, engine, chat_id: int, call, me_id: int, me_hash: int, client: TelegramClient
):
    _ensure_pytgcalls()
    join_as = InputPeerUser(user_id=me_id, access_hash=me_hash)

    await engine.play(
        chat_id,
        None,
        config=GroupCallConfig(join_as=join_as, auto_start=False)
    )
    try:
        await engine.mute(chat_id)
    except Exception as e:
        logging.debug(f"[{phone}] engine mute: {e}")
    try:
        await client(EditGroupCallParticipantRequest(
            call=call, participant=InputPeerSelf(), muted=True
        ))
    except Exception as e:
        logging.debug(f"[{phone}] mtproto mute: {e}")


async def _conn_state(engine, chat_id: int):
    try:
        calls = await engine.calls
        if chat_id not in calls:
            return False, "NOT_IN_CALL"
        return True, "OK"
    except Exception as e:
        if MTProtoClientNotConnected is not None and isinstance(e, MTProtoClientNotConnected):
            return False, "MTPROTO_DISCONNECTED"
        return True, "UNKNOWN"


# ─── SINGLE GLOBAL WATCHDOG (WITH PERIODIC MEMORY TRIM) ───────────────────────
async def _smart_rebuild_and_rejoin(phone: str, state: dict):
    _ensure_pytgcalls()
    accs = load_accounts()
    info = accs.get(phone)
    if not info:
        raise RuntimeError(f"{phone}: account removed")

    client = state["client"]
    need_rebuild = False
    try:
        if not client.is_connected():
            await client.connect()
        if not await client.is_user_authorized():
            need_rebuild = True
    except Exception:
        need_rebuild = True

    if need_rebuild:
        _drop_engine(phone)
        await _drop_client(phone)
        client = await get_client(phone, info)
        state["client"] = client
        me = await client.get_me()
        state["me_id"] = int(me.id)
        state["me_hash"] = int(getattr(me, "access_hash", 0) or 0)
        del me

    engine = await _get_engine(phone, client)
    state["engine"] = engine

    if state.get("link"):
        try:
            entity = await _resolve_and_join(client, state["link"])
            if entity is not None:
                fresh_call = await _fetch_active_call(client, entity)
                if fresh_call is not None:
                    inp_ent, is_ch, raw_id = _compact_input_entity(entity)
                    state["call"] = fresh_call
                    state["input_entity"] = inp_ent
                    state["is_channel"] = is_ch
                    state["raw_entity_id"] = raw_id
                    state["chat_id"] = get_peer_id(entity)
                    sid = state.get("sid")
                    if sid in live_sessions:
                        live_sessions[sid]["calls"][phone] = fresh_call
                else:
                    raise NoActiveGroupCall()
                del entity
        except Exception as e:
            if NoActiveGroupCall is not None and isinstance(e, NoActiveGroupCall):
                raise
            logging.debug(f"[WATCHDOG] {phone} call refresh skipped: {e}")

    await _engine_join_listener(
        phone, state["engine"], state["chat_id"],
        state["call"], state["me_id"], state["me_hash"], state["client"]
    )

    if need_rebuild and bot_settings.get("auto_remute"):
        for old_h in live_handlers.pop(phone, []):
            try:
                client.remove_event_handler(old_h)
            except Exception:
                pass
        handler = _make_remute_handler(client, state["call"], state["me_id"], phone)
        client.add_event_handler(handler, events.Raw(UpdateGroupCallParticipants))
        live_handlers.setdefault(phone, []).append(handler)


async def _rejoin_single(sem: asyncio.Semaphore, phone: str, state: dict):
    async with sem:
        if live_state.get(phone) is not state:
            return
        try:
            state["status"] = "RECONNECTING"
            await asyncio.wait_for(_smart_rebuild_and_rejoin(phone, state), timeout=90)
            if live_state.get(phone) is not state:
                # Rejoin চলাকালীন leave/remove হয়ে গেছে — untracked রাখা যাবে না
                await _teardown_account(phone, leave_channel=False)
                return
            state["rejoins"] = state.get("rejoins", 0) + 1
            state["fails"] = 0
            state["status"] = "ACTIVE"
        except (AuthKeyUnregisteredError, AuthKeyInvalidError, UserDeactivatedError, UserDeactivatedBanError) as e:
            state["status"] = "SESSION_DEAD"
            logging.error("[WATCHDOG] session dead: %s", _redact(e))
        except RuntimeError as e:
            msg_l = str(e).lower()
            if "session expired" in msg_l or "banned" in msg_l or "logged out" in msg_l:
                state["status"] = "SESSION_DEAD"
            elif "account removed" in msg_l:
                state["status"] = "ENDED"
            else:
                state["fails"] = state.get("fails", 0) + 1
                state["status"] = "ENDED" if state["fails"] >= 10 else "RECONNECTING"
            logging.error("[WATCHDOG] rejoin runtime error: %s", _redact(e))
        except (asyncio.TimeoutError, TimeoutError):
            state["fails"] = state.get("fails", 0) + 1
            state["status"] = "ENDED" if state["fails"] >= 10 else "RECONNECTING"
            _drop_engine(phone)
            await _drop_client(phone)
            logging.warning("[WATCHDOG] rejoin timed out (90s)")
        except Exception as e:
            if NoActiveGroupCall is not None and isinstance(e, NoActiveGroupCall):
                state["status"] = "ENDED"
                logging.warning(f"[WATCHDOG] {phone} ⛔ live ended")
            elif MTProtoClientNotConnected is not None and isinstance(e, MTProtoClientNotConnected):
                state["fails"] = state.get("fails", 0) + 1
                state["status"] = "RECONNECTING"
                _drop_engine(phone)
                await _drop_client(phone)
            else:
                state["fails"] = state.get("fails", 0) + 1
                if state["fails"] >= 10:
                    state["status"] = "ENDED"
                    logging.error(f"[WATCHDOG] {phone} ❌ giving up after 10 failed rejoins")
                else:
                    state["status"] = "RECONNECTING"
                logging.exception(f"[WATCHDOG] {phone} ⚠️ rejoin failed")


async def _cleanup_ended_sessions():
    for sid, sess in list(live_sessions.items()):
        phones = sess.get("phones", [])
        if not phones:
            if sess.get("joining") or time.monotonic() - sess.get("started_at", 0) < 600:
                continue  # join in progress: never delete mid-join (H1)
            live_sessions.pop(sid, None)
            _sync_resume_state_bg()
            continue
        statuses = [live_state.get(ph, {}).get("status", "ENDED") for ph in phones]
        if all(st in ("ENDED", "SESSION_DEAD") for st in statuses):
            link = sess.get("link", "Live")
            chat_id = sess["owner_chat_id"]
            await _do_leave_session(sid)
            if _bot_app_ref is not None:
                try:
                    await _bot_app_ref.bot.send_message(
                        chat_id,
                        f"ℹ️ Live [{sid}] ended ({link}).\n"
                        f"All {len(phones)} accounts were disconnected to free RAM.",
                        reply_markup=_kb_for_chat(chat_id)
                    )
                except Exception:
                    pass


async def _watchdog_cycle(rejoin_sem, cycle):

        to_rejoin = []
        for phone, state in list(live_state.items()):
            if state.get("status") in ("ENDED", "SESSION_DEAD"):
                continue
            in_call, st_name = await _conn_state(state["engine"], state["chat_id"])
            if st_name == "UNKNOWN":
                state["unknown_count"] = state.get("unknown_count", 0) + 1
                if state["unknown_count"] < 3:
                    await asyncio.sleep(0.15)
                    continue
                st_name = "UNKNOWN x3"
            else:
                state["unknown_count"] = 0
            if in_call and st_name == "OK" and state["client"].is_connected():
                state["status"] = "ACTIVE"
            else:
                logging.warning(f"[WATCHDOG] {phone} 🔄 {st_name} → queued for rejoin")
                to_rejoin.append((phone, state))
            await asyncio.sleep(0.15)

        if to_rejoin:
            await asyncio.gather(
                *(_rejoin_single(rejoin_sem, ph, st) for ph, st in to_rejoin)
            )

        await _cleanup_ended_sessions()
        await _retry_pending_cloud()

        # Periodic memory sweep every 2 cycles (~100s) to prevent RSS creep
        if cycle % 2 == 0:
            await _cleanup_idle_clients()
            _reclaim_memory(prune_caches=True)


async def _global_watchdog_loop():
    logging.info(f"[WATCHDOG] Global monitor started (every {KEEPALIVE_INTERVAL}s)")
    rejoin_sem = asyncio.Semaphore(REJOIN_CONCURRENCY)
    cycle = 0
    try:
        while live_state:
            await asyncio.sleep(KEEPALIVE_INTERVAL)
            if not live_state:
                break
            cycle += 1
            try:
                await _watchdog_cycle(rejoin_sem, cycle)
            except asyncio.CancelledError:
                raise
            except Exception:
                # একটা cycle fail করলেও watchdog মরবে না
                logging.exception("[WATCHDOG] cycle failed, continuing")
    except asyncio.CancelledError:
        logging.info("[WATCHDOG] Global monitor stopped")
        raise


def _ensure_global_watchdog():
    global _global_watchdog_task
    if _global_watchdog_task is None or _global_watchdog_task.done():
        _global_watchdog_task = asyncio.create_task(_global_watchdog_loop())


def _stop_global_watchdog():
    global _global_watchdog_task
    if _global_watchdog_task and not _global_watchdog_task.done():
        _global_watchdog_task.cancel()
    _global_watchdog_task = None


# ─── AUTO-RESUME ON STARTUP ───────────────────────────────────────────────────
async def _auto_resume_on_startup(app: Application):
    if not bot_settings.get("auto_resume"):
        return
    saved = list(bot_settings.get("resume_sessions", []))
    if not saved or not load_accounts():
        return
    await asyncio.sleep(4)
    remaining = []
    for item in saved:
        try:
            if not isinstance(item, dict):
                continue
            exp = item.get("expires_at_epoch")
            rem = None
            if exp is not None:
                rem = float(exp) - time.time()
                if rem <= 15:
                    continue  # expired: consumed, do not retry next restart (M10)
            chat_id = int(item["chat_id"])
            user_id = int(item.get("user_id") or chat_id)
            link = str(item["link"])
            count = int(item["count"])
            timer_mins = int(item.get("timer_mins", 0))
        except Exception as e:
            logging.error("[AUTO-RESUME] bad saved item skipped: %s", _redact(e))
            continue
        free_cnt = len(_free_phones())
        if free_cnt < count:
            try:
                await app.bot.send_message(
                    chat_id,
                    f"⚠️ Auto-resume [{_short_link_label(link)}]: only {free_cnt}/{count} "
                    f"free accounts available, joining with {free_cnt}.",
                )
            except Exception:
                pass
        try:
            await _do_join_session(
                chat_id, app.bot, user_id, link, count,
                timer_mins=timer_mins, remaining_secs=rem, is_resume=True,
            )
        except Exception as e:
            logging.error("[AUTO-RESUME] Failed: %s", _redact(e))
        # Consumed either way: success re-snapshots via _sync_resume_state_bg,
        # failure must not retry forever on every restart (M10).
    if bot_settings.get("resume_sessions") == saved:
        bot_settings["resume_sessions"] = remaining
        save_settings_local(bot_settings)


# ─── MULTI-LIVE STATUS DASHBOARD & CLEAN LEAVE ────────────────────────────────
def _build_live_status(chat_id: int):
    cur_ram = _process_ram_mb()
    per_acc = ""
    if cur_ram > 0 and _base_ram_mb > 0 and len(live_state) > 0:
        avg = max(0.0, (cur_ram - _base_ram_mb) / len(live_state))
        per_acc = f" • ~{avg:.1f} MB/acc"
    ram_line = f"  🧠  Bot RAM     »  <b>{cur_ram} MB</b>{per_acc}\n" if cur_ram else ""
    db_line = f"  🗄️  Database    »  {'🔥 Firebase' if current_db_mode == 'firebase' else '💾 Local JSON'}\n"
    free_cnt = len(_free_phones())

    sessions = _chat_sessions(chat_id)
    if not sessions:
        return (
            f"📊  <b>LIVE STATUS</b>\n"
            f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            f"  🔴  Status      »  Offline\n"
            f"  👥  Free Accs   »  <b>{free_cnt}</b>\n"
            f"  🎯  Monitors    »  <b>{len(wait_monitors)}</b>\n"
            f"{db_line}"
            f"{ram_line}"
            f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            f"Tap 🚀 Join Live to start."
        ), InlineKeyboardMarkup([[Btn("🧹 Free RAM Now", callback_data="free_ram_now", style="primary")]])

    lines = [
        f"📊  <b>LIVE STATUS ({len(sessions)} ACTIVE)</b>",
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
    ]
    buttons = []
    for sess in sessions[:10]:
        sid = sess["sid"]
        phones = sess.get("phones", [])
        elapsed = _format_duration(time.monotonic() - sess.get("started_at", time.monotonic()))
        active_cnt = sum(1 for ph in phones if live_state.get(ph, {}).get("status") == "ACTIVE")
        reconn_cnt = sum(1 for ph in phones if live_state.get(ph, {}).get("status") == "RECONNECTING")
        total_rejoins = sum(live_state.get(ph, {}).get("rejoins", 0) for ph in phones)

        if sess.get("expires_at"):
            left_s = max(0, sess["expires_at"] - time.monotonic())
            tmr_str = f"⏱️ {_format_duration(left_s)} left"
        else:
            tmr_str = "♾️ Unlimited"

        lines.append(
            f"🟢 <b>[{sid}]</b> <code>{_h(_short_link_label(sess['link']))}</code>\n"
            f"   ✅ In Call: <b>{active_cnt}/{len(phones)}</b> | 🔄 {reconn_cnt} | 🛡️ {total_rejoins}\n"
            f"   ⏳ Up: {elapsed} | {tmr_str}"
        )
        row = []
        if free_cnt > 0:
            row.append(Btn(f"➕ Add [{sid}]", callback_data=f"add_more:{sid}", style="success"))
        row.append(Btn(f"🔴 Leave [{sid}]", callback_data=f"leave_sid:{sid}", style="danger"))
        buttons.append(row)

    if len(sessions) > 10:
        lines.append(f"  …আরো {len(sessions) - 10}টা live (প্রথম ১০টা দেখানো হলো)")
    lines.append("▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰")
    lines.append(f"  👥  Free Accs   »  <b>{free_cnt}</b>")
    if ram_line:
        lines.append(ram_line.rstrip("\n"))
    lines.append(db_line.rstrip("\n"))

    bottom = [
        Btn("🔄 Refresh", callback_data="status_refresh", style="primary"),
        Btn("🧹 Free RAM", callback_data="free_ram_now", style="success"),
    ]
    buttons.append(bottom)
    if len(sessions) > 1:
        buttons.append([Btn("🔴 Leave All Lives", callback_data="leave_all_lives", style="danger")])

    return "\n".join(lines), InlineKeyboardMarkup(buttons)


async def live_status_handler(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    text, markup = _build_live_status(chat_id)
    await update.message.reply_text(
        text,
        parse_mode="HTML",
        reply_markup=markup or _kb_for_chat(chat_id, uid)
    )
    return MAIN_MENU


async def status_refresh_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer("🔄 Refreshed")
    text, markup = _build_live_status(q.message.chat_id)
    try:
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception:
        pass


async def _teardown_account(phone: str, leave_channel: bool = None):
    if leave_channel is None:
        leave_channel = bool(bot_settings.get("auto_leave_channel", False))

    state = live_state.pop(phone, None)
    client = active_clients.get(phone) or (state.get("client") if state else None)

    _left_via_engine = False
    if state and state.get("engine") and state.get("chat_id") is not None:
        try:
            await asyncio.wait_for(state["engine"].leave_call(state["chat_id"]), timeout=15)
            _left_via_engine = True
        except Exception as e:
            if NotInCallError is not None and isinstance(e, NotInCallError):
                _left_via_engine = True
            else:
                logging.debug("Could not leave call via engine", exc_info=True)
    if not _left_via_engine and state and state.get("call") and client and client.is_connected():
        try:
            await client(LeaveGroupCallRequest(call=state["call"], source=0))
        except Exception:
            pass

    if client:
        for handler in live_handlers.pop(phone, []):
            try:
                client.remove_event_handler(handler)
            except Exception:
                pass
    else:
        live_handlers.pop(phone, None)

    # Optional: Auto-Leave Channel/Group using lightweight InputChannel / chat_id
    if leave_channel and state and state.get("input_entity") is not None and client:
        try:
            if not client.is_connected():
                await client.connect()
            if state.get("is_channel"):
                await client(LeaveChannelRequest(state["input_entity"]))
            else:
                await client(DeleteChatUserRequest(chat_id=int(state["input_entity"]), user_id=InputPeerSelf()))
        except Exception as e:
            logging.debug(f"[LEAVE-CH] {phone} skipped: {e}")

    _drop_engine(phone)
    active_clients.pop(phone, None)
    if client:
        try:
            await client.disconnect()
        except Exception:
            pass


def _detach_phone_from_sessions(phone: str):
    for sid, sess in list(live_sessions.items()):
        if phone in sess.get("phones", []):
            sess["phones"] = [x for x in sess["phones"] if x != phone]
            sess.get("calls", {}).pop(phone, None)
            if not sess["phones"]:
                t = sess.get("timer_task")
                if t and not t.done():
                    t.cancel()
                live_sessions.pop(sid, None)


async def _do_leave_session(sid: str) -> int:
    session = live_sessions.pop(sid, None)
    if not session:
        return -1

    t = session.get("timer_task")
    if t and not t.done():
        t.cancel()

    phones = list(session.get("phones", []))
    sem = asyncio.Semaphore(LEAVE_CONCURRENCY)
    left = 0
    lock = asyncio.Lock()

    async def _leave_one(phone: str):
        nonlocal left
        async with sem:
            try:
                await _teardown_account(phone)
                async with lock:
                    left += 1
            except Exception as e:
                logging.error(f"[LEAVE:{sid}] {phone}: {e}")

    await asyncio.gather(*(_leave_one(ph) for ph in phones))

    if not live_state:
        _stop_global_watchdog()
    _sync_resume_state_bg()
    _reclaim_memory(prune_caches=True)
    return left


async def _do_leave_all_for_chat(chat_id: int) -> int:
    sids = [s["sid"] for s in _chat_sessions(chat_id)]
    if not sids:
        return -1
    total_left = 0
    for sid in sids:
        res = await _do_leave_session(sid)
        if res > 0:
            total_left += res
    return total_left


async def live_leave_reply(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    chat_id = update.effective_chat.id
    uid = update.effective_user.id
    sessions = _chat_sessions(chat_id)
    if not sessions:
        await update.message.reply_text("⚠️ No active live session found.", reply_markup=_kb_for_chat(chat_id, uid))
        return MAIN_MENU

    if len(sessions) == 1:
        sid = sessions[0]["sid"]
        await update.message.reply_text(f"⏳ Leaving live [{sid}] & reclaiming RAM...")
        left = await _do_leave_session(sid)
        ram = _process_ram_mb()
        ram_line = f"  🧠  Bot RAM        »  {ram} MB\n" if ram else ""
        ch_line = "  🚪  Left Channel   »  Yes\n" if bot_settings.get("auto_leave_channel") else ""
        await update.message.reply_text(
            f"👋  SESSION ENDED [{sid}]\n"
            f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
            f"  ✅  Left Successfully\n"
            f"  📊  Accounts Left  »  {max(0, left)}\n"
            f"{ch_line}"
            f"{ram_line}"
            f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
            reply_markup=_kb_for_chat(chat_id, uid)
        )
        return MAIN_MENU

    buttons = [
        [Btn(f"🔴 Leave [{s['sid']}] {_short_link_label(s['link'])} ({len(s['phones'])})", callback_data=f"leave_sid:{s['sid']}", style="danger")]
        for s in sessions
    ]
    buttons.append([Btn(f"💥 Leave ALL ({len(sessions)} Lives)", callback_data="leave_all_lives", style="danger")])
    buttons.append([Btn("❌ Cancel", callback_data="close_panel")])
    await update.message.reply_text(
        "🔴  <b>CHOOSE LIVE TO LEAVE</b>\n"
        "Select a specific live session or leave all:",
        parse_mode="HTML",
        reply_markup=InlineKeyboardMarkup(buttons)
    )
    return MAIN_MENU


async def leave_sid_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    sid = q.data.split(":", 1)[1]
    sess = live_sessions.get(sid)
    if not sess:
        await q.answer("⚠️ Already ended.", show_alert=True)
        return
    if not _can_control(q.from_user.id, sess.get("owner_chat_id"), sess.get("owner_user_id")):
        await q.answer("⛔ This session belongs to another admin.", show_alert=True)
        return
    await q.answer("⏳ Leaving live...")
    chat_id = q.message.chat_id
    left = await _do_leave_session(sid)
    ram = _process_ram_mb()
    await q.edit_message_text(f"👋 Left live [{sid}] ({max(0, left)} accounts) • RAM: {ram} MB")
    await ctx.bot.send_message(chat_id, "Updated 👇", reply_markup=_kb_for_chat(chat_id, q.from_user.id))


async def leave_all_lives_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer("⏳ Leaving all lives...")
    chat_id = q.message.chat_id
    left = await _do_leave_all_for_chat(chat_id)
    ram = _process_ram_mb()
    await q.edit_message_text(f"👋 Left all active lives ({max(0, left)} accounts) • RAM: {ram} MB")
    await ctx.bot.send_message(chat_id, "Main menu 👇", reply_markup=_kb_for_chat(chat_id, q.from_user.id))


# ─── REMOVE ACCOUNT CALLBACKS ─────────────────────────────────────────────────
async def remove_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    phone = q.data.split(":", 1)[1]
    accs = load_accounts()
    info = accs.get(phone)
    if not info:
        await q.edit_message_text("⚠️ Account not found.")
        return
    name = info.get("name", phone)
    await q.edit_message_text(
        f"⚠️  CONFIRM REMOVE\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  👤  {name}\n"
        f"  📱  {phone}\n\n"
        f"  Remove this account?",
        reply_markup=InlineKeyboardMarkup([
            [
                Btn("✅ Yes, Remove", callback_data=f"confirm_remove:{phone}", style="success"),
                Btn("❌ Cancel",      callback_data="cancel_remove",           style="danger"),
            ]
        ])
    )


async def remove_all_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    n = len(load_accounts(readonly=True))
    await q.edit_message_text(
        f"⚠️  CONFIRM REMOVE ALL\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  This will remove all\n"
        f"  {n} accounts permanently.",
        reply_markup=InlineKeyboardMarkup([
            [
                Btn("✅ Yes, Remove All", callback_data="confirm_remove_all", style="success"),
                Btn("❌ Cancel",          callback_data="cancel_remove",      style="danger"),
            ]
        ])
    )


async def confirm_remove_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    phone = q.data.split(":", 1)[1]
    accs = load_accounts()
    info = accs.get(phone)
    if info is None:
        await q.edit_message_text("⚠️ Account not found.")
        return
    name = info.get("name", phone)
    await _teardown_account(phone, leave_channel=False)
    _disk_ok, cloud_ok = await persist_remove_account(phone)
    _detach_phone_from_sessions(phone)
    if not live_state:
        _stop_global_watchdog()
    _sync_resume_state_bg()
    _reclaim_memory(prune_caches=True)
    await q.edit_message_text(
        f"✅  ACCOUNT REMOVED\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  👤  {name} has been\n"
        f"  removed successfully.\n"
        + ("" if cloud_ok else "  ⚠️ Cloud delete failed — saved locally, will retry.\n")
        + f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  Remaining  »  {len(load_accounts(readonly=True))} accounts"
    )


async def confirm_remove_all_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    accs = load_accounts()
    for sess in list(live_sessions.values()):
        t = sess.get("timer_task")
        if t and not t.done():
            t.cancel()
    sem = asyncio.Semaphore(LEAVE_CONCURRENCY)

    async def _td(ph):
        async with sem:
            await _teardown_account(ph, leave_channel=False)

    await asyncio.gather(*(_td(ph) for ph in list(accs.keys())), return_exceptions=True)
    live_sessions.clear()
    _stop_global_watchdog()
    _disk_ok, cloud_ok = await persist_clear_accounts()
    _sync_resume_state_bg()
    _reclaim_memory(prune_caches=True)
    await q.edit_message_text(
        "✅  ALL ACCOUNTS REMOVED\n"
        "▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        "  All accounts have been\n"
        "  removed successfully."
        + ("" if cloud_ok else "\n  ⚠️ Cloud delete failed — saved locally, will retry.")
    )


async def cancel_remove_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not is_admin_user(q.from_user.id):
        await q.answer("⛔ Only owner/admin!", show_alert=True)
        return
    await q.answer()
    await q.edit_message_text("❌ Cancelled.")


async def noop_cb(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.callback_query.answer()


# ─── ADMIN COMMANDS ────────────────────────────────────────────────────────────
async def cmd_add(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_owner(update):
        await update.message.reply_text("⛔ This command is for the Owner only.")
        return
    if not ctx.args:
        await update.message.reply_text(
            "📖 <b>Usage:</b> <code>/add user_id</code>\nExample: <code>/add 123456789</code>",
            parse_mode="HTML"
        )
        return
    try:
        uid = int(ctx.args[0])
    except ValueError:
        await update.message.reply_text("❌ user_id must be a number.")
        return
    if uid <= 0:
        await update.message.reply_text("❌ user_id must be a positive number.")
        return
    if uid in OWNER_IDS:
        await update.message.reply_text("⚠️ This is your own owner ID.")
        return
    if uid in admins:
        await update.message.reply_text(f"⚠️ <code>{uid}</code> is already an admin.", parse_mode="HTML")
        return
    admins.add(uid)
    cloud_ok = await persist_config()
    await update.message.reply_text(
        f"✅ <b>Admin added:</b> <code>{uid}</code>"
        + ("" if cloud_ok else "\n⚠️ Cloud save failed — saved locally, will retry."),
        parse_mode="HTML")


async def cmd_rm(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_owner(update):
        await update.message.reply_text("⛔ This command is for the Owner only.")
        return
    if not ctx.args:
        admins_list = "\n".join(f"• <code>{a}</code>" for a in sorted(admins)) or "(no admins)"
        await update.message.reply_text(
            "📖 <b>Usage:</b> <code>/rm user_id</code>\n\n<b>Current admins:</b>\n" + admins_list,
            parse_mode="HTML"
        )
        return
    try:
        uid = int(ctx.args[0])
    except ValueError:
        await update.message.reply_text("❌ user_id must be a number.")
        return
    if uid not in admins:
        await update.message.reply_text(f"⚠️ <code>{uid}</code> is not an admin.", parse_mode="HTML")
        return
    admins.discard(uid)
    cloud_ok = await persist_config()
    await update.message.reply_text(
        f"🗑️ <code>{uid}</code> admin access removed."
        + ("" if cloud_ok else "\n⚠️ Cloud save failed — saved locally, will retry."),
        parse_mode="HTML")


async def cmd_admins(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return
    owners = "👑 Owners: " + ", ".join(f"<code>{o}</code>" for o in sorted(OWNER_IDS)) + "\n"
    admins_list = "\n".join(f"• <code>{a}</code>" for a in sorted(admins)) or "(no admins)"
    await update.message.reply_text(
        owners + "\n<b>Admins:</b>\n" + admins_list,
        parse_mode="HTML"
    )


async def cmd_ram(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Quick command to trim RAM & show per-account memory usage."""
    if not is_admin(update):
        return
    dropped = await _cleanup_idle_clients()
    before, after = _reclaim_memory(prune_caches=True)
    saved = max(0.0, round(before - after, 1))
    avg_line = ""
    if after > 0 and _base_ram_mb > 0 and len(live_state) > 0:
        avg = max(0.0, (after - _base_ram_mb) / len(live_state))
        avg_line = f"  📉 Per Account » <b>~{avg:.1f} MB</b>\n"
    await update.message.reply_text(
        f"🧠  <b>RAM REPORT</b>\n"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰\n"
        f"  🔹 Base RAM    » <b>{_base_ram_mb} MB</b>\n"
        f"  🔹 Current RAM » <b>{after} MB</b>\n"
        f"  🧹 Just Freed  » <b>{saved} MB</b> (Idle dropped: {dropped})\n"
        f"  👥 In Live     » <b>{len(live_state)}</b> accounts\n"
        f"{avg_line}"
        f"▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰▰",
        parse_mode="HTML"
    )


async def conv_timeout(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Conversation timed out: disconnect pending login client (M2)."""
    await _cleanup_pending(ctx)
    return ConversationHandler.END


async def cmd_cancel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not is_admin(update):
        return ConversationHandler.END
    await _cleanup_pending(ctx)
    for key in ("live_link", "join_count", "proxy_target", "fb_panel_msg_id", "link_mode", "count_mode", "add_more_sid"):
        ctx.user_data.pop(key, None)
    if update.message:
        uid = update.effective_user.id if update.effective_user else update.effective_chat.id
        await update.message.reply_text(
            "❌ Cancelled.",
            reply_markup=_kb_for_chat(update.effective_chat.id, uid)
        )
    return MAIN_MENU


# ─── GLOBAL ERROR HANDLER ──────────────────────────────────────────────────────
async def global_error_handler(update: object, ctx: ContextTypes.DEFAULT_TYPE):
    global _last_error_alert_at
    logging.error("Unhandled bot exception:", exc_info=ctx.error)
    now = time.monotonic()
    if (now - _last_error_alert_at) < ERROR_ALERT_COOLDOWN:
        return
    _last_error_alert_at = now
    snippet = _redact(f"{type(ctx.error).__name__}: {ctx.error}")[:500]
    try:
        await ctx.bot.send_message(OWNER_ID, f"🚨 Bot Error Alert:\n\n{snippet}\n(full traceback in server log)")
    except Exception:
        logging.debug("Could not send error alert to owner", exc_info=True)


# ─── HEALTH CHECK SERVER ───────────────────────────────────────────────────────
async def health_handler(request):
    # Public health check: internal counts/RAM/DB mode leak করা যাবে না
    return web.json_response({"status": "ok"}, status=200)


async def start_health_server():
    web_app = web.Application()
    web_app.router.add_get("/", health_handler)
    web_app.router.add_get("/health", health_handler)
    runner = web.AppRunner(web_app)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", PORT)
    await site.start()
    logging.info(f"✅ Health server running on port {PORT}")
    return runner


# ─── MAIN ──────────────────────────────────────────────────────────────────────
async def main():
    global _bot_app_ref, _base_ram_mb
    await init_firebase_from_file()

    health_runner = await start_health_server()

    app = Application.builder().token(BOT_TOKEN).concurrent_updates(True).build()
    _bot_app_ref = app

    conv_callbacks = [
        CallbackQueryHandler(accounts_page_cb,  pattern=r"^acc_page:\d+$"),
        CallbackQueryHandler(proxy_menu_cb,     pattern=r"^proxy_menu:"),
        CallbackQueryHandler(proxy_set_cb,      pattern=r"^proxy_set:"),
        CallbackQueryHandler(proxy_clear_cb,    pattern=r"^proxy_clear:"),
        CallbackQueryHandler(fb_upload_cb,      pattern=r"^fb_upload$"),
        CallbackQueryHandler(cfg_rate_menu_cb,  pattern=r"^cfg_rate_menu$"),
        CallbackQueryHandler(cfg_rate_set_cb,   pattern=r"^cfg_rate_set:"),
        CallbackQueryHandler(cfg_rate_custom_cb,pattern=r"^cfg_rate_custom$"),
        CallbackQueryHandler(fav_manage_cb,     pattern=r"^fav_manage$"),
        CallbackQueryHandler(fav_add_cb,        pattern=r"^fav_add$"),
        CallbackQueryHandler(fav_del_cb,        pattern=r"^fav_del:\d+$"),
        CallbackQueryHandler(fav_quick_join_cb, pattern=r"^fav_quick_join:\d+$"),
        CallbackQueryHandler(add_more_cb,       pattern=r"^add_more:"),
        CallbackQueryHandler(wait_new_cb,       pattern=r"^wait_new$"),
    ]

    conv = ConversationHandler(
        entry_points=[
            CommandHandler("start", cmd_start),
            CommandHandler("firebase", firebase_panel),
            CommandHandler("settings", settings_panel),
            CommandHandler("rate", cmd_rate),
            MessageHandler(filters.Regex(_MENU_BUTTON_REGEX) & ~filters.COMMAND, menu_handler),
            *conv_callbacks,
        ],
        states={
            MAIN_MENU: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, menu_handler),
                *conv_callbacks,
            ],
            WAIT_PHONE: [MessageHandler(filters.TEXT & ~filters.COMMAND, got_phone)],
            WAIT_CODE:  [MessageHandler(filters.TEXT & ~filters.COMMAND, got_code)],
            WAIT_2FA:   [MessageHandler(filters.TEXT & ~filters.COMMAND, got_2fa)],
            WAIT_LINK: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, got_link),
                CallbackQueryHandler(fav_pick_cb,    pattern=r"^fav_pick:\d+$"),
                CallbackQueryHandler(cancel_join_cb, pattern=r"^cancel_join$"),
            ],
            WAIT_COUNT: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, got_count),
                CallbackQueryHandler(got_count_cb,   pattern=r"^join_cnt:\d+$"),
                CallbackQueryHandler(cancel_join_cb, pattern=r"^cancel_join$"),
            ],
            WAIT_TIMER: [
                MessageHandler(filters.TEXT & ~filters.COMMAND, got_timer_text),
                CallbackQueryHandler(got_timer_cb,   pattern=r"^join_tmr:\d+$"),
                CallbackQueryHandler(cancel_join_cb, pattern=r"^cancel_join$"),
            ],
            WAIT_IMPORT: [
                MessageHandler(filters.Document.ALL & ~filters.COMMAND, got_import_file),
                MessageHandler(filters.TEXT & ~filters.COMMAND, got_import_file),
            ],
            WAIT_PROXY: [MessageHandler(filters.TEXT & ~filters.COMMAND, got_proxy)],
            WAIT_FIREBASE: [
                MessageHandler(filters.Document.ALL & ~filters.COMMAND, got_firebase_input),
                MessageHandler(filters.TEXT & ~filters.COMMAND, got_firebase_input),
                CallbackQueryHandler(fb_cancel_cb, pattern=r"^fb_cancel$"),
            ],
            WAIT_JOIN_RATE: [MessageHandler(filters.TEXT & ~filters.COMMAND, got_join_rate)],
            ConversationHandler.TIMEOUT: [MessageHandler(filters.ALL, conv_timeout)],
        },
        fallbacks=[CommandHandler("cancel", cmd_cancel)],
        allow_reentry=True,
        conversation_timeout=600,  # ১০ মিনিট idle থাকলে state নিজে শেষ হবে
    )

    app.add_handler(conv)
    app.add_handler(CallbackQueryHandler(remove_cb,             pattern=r"^remove:"))
    app.add_handler(CallbackQueryHandler(remove_all_cb,         pattern=r"^remove_all$"))
    app.add_handler(CallbackQueryHandler(confirm_remove_cb,     pattern=r"^confirm_remove:"))
    app.add_handler(CallbackQueryHandler(confirm_remove_all_cb, pattern=r"^confirm_remove_all$"))
    app.add_handler(CallbackQueryHandler(cancel_remove_cb,      pattern=r"^cancel_remove$"))
    app.add_handler(CallbackQueryHandler(remove_dead_cb,        pattern=r"^remove_dead$"))
    app.add_handler(CallbackQueryHandler(status_refresh_cb,     pattern=r"^status_refresh$"))
    app.add_handler(CallbackQueryHandler(leave_sid_cb,          pattern=r"^leave_sid:"))
    app.add_handler(CallbackQueryHandler(leave_all_lives_cb,    pattern=r"^leave_all_lives$"))
    app.add_handler(CallbackQueryHandler(fav_save_sid_cb,       pattern=r"^fav_save:"))
    app.add_handler(CallbackQueryHandler(wait_refresh_cb,       pattern=r"^wait_refresh$"))
    app.add_handler(CallbackQueryHandler(wait_stop_cb,          pattern=r"^wait_stop:"))
    app.add_handler(CallbackQueryHandler(cfg_toggle_cb,         pattern=r"^cfg_toggle:"))
    app.add_handler(CallbackQueryHandler(cfg_back_cb,           pattern=r"^cfg_back$"))
    app.add_handler(CallbackQueryHandler(free_ram_now_cb,       pattern=r"^free_ram_now$"))
    app.add_handler(CallbackQueryHandler(quick_export_cb,       pattern=r"^quick_export$"))
    app.add_handler(CallbackQueryHandler(fb_sync_cb,            pattern=r"^fb_sync$"))
    app.add_handler(CallbackQueryHandler(fb_disconnect_cb,      pattern=r"^fb_disconnect$"))
    app.add_handler(CallbackQueryHandler(close_panel_cb,        pattern=r"^close_panel$"))
    app.add_handler(CallbackQueryHandler(noop_cb,               pattern=r"^noop$"))
    app.add_handler(CommandHandler("add",    cmd_add))
    app.add_handler(CommandHandler("rm",     cmd_rm))
    app.add_handler(CommandHandler("admins", cmd_admins))
    app.add_handler(CommandHandler("backup", cmd_backup))
    app.add_handler(CommandHandler("ram",    cmd_ram))
    app.add_error_handler(global_error_handler)

    _reclaim_memory(prune_caches=False)
    _base_ram_mb = _process_ram_mb()

    print(
        f"🤖 Bot Max-RAM Lite starting... (DB={current_db_mode}, Base RAM={_base_ram_mb} MB)",
        flush=True
    )
    async with app:
        await app.bot.delete_webhook(drop_pending_updates=True)
        await asyncio.sleep(1)
        await app.start()
        await app.updater.start_polling(
            drop_pending_updates=True,
            allowed_updates=Update.ALL_TYPES,
        )
        print(f"✅ Bot Max-RAM Lite is running! (RAM={_process_ram_mb()} MB)", flush=True)

        _spawn_bg(_auto_resume_on_startup(app))

        stop_event = asyncio.Event()
        loop = asyncio.get_running_loop()
        for sig in (signal.SIGTERM, signal.SIGINT):
            try:
                loop.add_signal_handler(sig, stop_event.set)
            except (NotImplementedError, RuntimeError):
                pass
        try:
            await stop_event.wait()
        except (KeyboardInterrupt, asyncio.CancelledError):
            pass
        finally:
            print("🛑 Shutting down gracefully...", flush=True)
            if app.updater and app.updater.running:
                try:
                    await asyncio.wait_for(app.updater.stop(), timeout=10)
                except Exception:
                    pass
            _stop_global_watchdog()
            for mon in list(wait_monitors.values()):
                t = mon.get("task")
                if t and not t.done():
                    t.cancel()
            wait_monitors.clear()
            for sess in list(live_sessions.values()):
                t = sess.get("timer_task")
                if t and not t.done():
                    t.cancel()
            for t in list(_bg_tasks):
                t.cancel()
            if _bg_tasks:
                try:
                    await asyncio.wait_for(
                        asyncio.gather(*list(_bg_tasks), return_exceptions=True), timeout=10
                    )
                except Exception:
                    pass
            if db_firebase is not None:
                await db_firebase.close()
            # সব account parallel teardown, প্রতিটার timeout সহ
            await asyncio.gather(
                *(asyncio.wait_for(_teardown_account(ph, leave_channel=False), timeout=20)
                  for ph in list(live_state)),
                return_exceptions=True,
            )
            live_sessions.clear()
            for cl in list(pending_clients.values()) + list(active_clients.values()):
                try:
                    await asyncio.wait_for(cl.disconnect(), timeout=10)
                except Exception:
                    pass
            pending_clients.clear()
            active_clients.clear()
            if app.running:
                try:
                    await asyncio.wait_for(app.stop(), timeout=10)
                except Exception:
                    pass
            await health_runner.cleanup()


if __name__ == "__main__":
    asyncio.run(main())
