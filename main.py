import asyncio
import base64
from collections import deque
import gc
import hashlib
import json
import shutil
import subprocess
import tempfile
import signal
import logging
import os
import random
import re
import threading
import time
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from database import Database
from audio_engine import (
    google_search_music,
    search_youtube_music,
    search_gfw_music,
    search_deezer_music,
    search_itunes_music,
    search_8d_music,
    search_parssource_music,
    search_google_web_music,
    PARSSOURCE_ONLY,
    test_parssource_api,
    download_audio,
    download_parssource_item,
    download_8d_audio,
    download_from_google_result,
    download_first_from_google_results,
    download_spotify_audio,
    apply_audio_effects,
    convert_video_to_mp3,
    get_audio_duration,
    IS_RAILWAY,
    get_irib_radio_catalog,
    get_irib_station_by_id,
    match_irib_stations,
    resolve_irib_station_urls,
    test_irib_station_connectivity,
    get_builtin_radio_stations,
    get_persian_radio_stations,
    search_radio_stations,
    resolve_radio_stream,
    RadioRelayStream,
    RADIO_BITRATE,
    start_radio_ffmpeg_relay,
    capture_radio_buffer,
    RADIO_START_BUFFER_SECONDS,
    RADIO_BUFFER_SECONDS,
    DOWNLOAD_DIR,
    cleanup_downloads,
)

# جلوگیری از چاپ شدن اطلاعات حساس سشن و کلید خصوصی rubpy در لاگ سرور
logging.basicConfig(level=logging.INFO)
logging.getLogger("rubpy").setLevel(logging.WARNING)
logging.getLogger("rubpy.client").setLevel(logging.WARNING)
print("[Main] Loaded main.py v2.15_clean_meta", flush=True)

# الگوهای پیش‌کامپایل‌شده برای پردازش سریع دستورات
RE_YT_URL = re.compile(r"https?://(?:www\.|m\.|music\.)?(?:youtube\.com|youtu\.be)/[^\s]+", re.I)
RE_SP_URL = re.compile(r"https?://(?:open\.spotify\.com|spotify\.link)/[^\s]+", re.I)
RE_FIRST_URL = re.compile(r"https?://[^\s]+", re.I)
RE_SEARCH_GOOGLE = re.compile(r"^(?:سرچ\s+گوگل|گوگل\s+سرچ|جستجو\s+گوگل|جست‌وجو\s+گوگل)\s+", re.I)
RE_PLAY_GOOGLE = re.compile(r"^(?:پخش\s+از\s+گوگل|پخش\s+گوگل|گوگل)\s+", re.I)
RE_SEARCH_8D = re.compile(
    r"^(?:(?:سرچ|جستجو|جست‌وجو)\s+(?:هشت\s*بعدی|هشت‌بعدی|8\s*بعدی|d8|8d)|(?:هشت\s*بعدی|هشت‌بعدی|d8|8d)\s+(?:سرچ|جستجو|جست‌وجو))\s+",
    re.I,
)
RE_PLAY_8D = re.compile(r"^پخش\s+(?:هشت\s*بعدی|هشت‌بعدی|8\s*بعدی|8d|d8)\s+", re.I)
RE_PLAY_SPOTIFY = re.compile(
    r"^(?:پخش\s+از\s+اسپاتیفای|پخش\s+از\s+استیفایی|پخش\s+از\s+استفایی|"
    r"پخش\s+اسپاتیفای|پخش\s+استیفایی|پخش\s+استفایی|"
    r"دانلود\s+از\s+اسپاتیفای|دانلود\s+از\s+استیفایی|"
    r"دانلود\s+اسپاتیفای|دانلود\s+استیفایی|اسپاتیفای|استیفایی|استفایی)\s+",
    re.I,
)
RE_PLAY_YT = re.compile(r"^(?:پخش\s+از\s+یوتیوب|پخش\s+یوتیوب|یوتیوب)\s+", re.I)
RE_SEARCH_CATALOG = re.compile(r"^(سرچ\s+دیزر|دیزر|سرچ\s+آیتونز|آیتونز)\s+", re.I)
RE_SEARCH_GENERAL = re.compile(
    r"^(?:سرچ\s+(?:آهنگ|اهنگ|موزیک|موسیقی)|(?:جستجو|جست‌وجو)\s+(?:آهنگ|اهنگ|موزیک|موسیقی)|سرچ|جستجو|جست‌وجو|خواننده)\s+",
    re.I,
)
RE_PAGE_SUFFIX = re.compile(r"(?:\s+صفحه\s+|\s+page\s+)(\d+)\s*$", re.I)
RE_ADD_QUEUE = re.compile(r"^(?:افزودن\s+به\s+صف|اضافه\s+به\s+صف|بعدش\s+پخش\s+کن)\s+", re.I)
RE_SEARCH_RADIO = re.compile(r"^(?:سرچ\s+رادیو|رادیو\s+سرچ|جستجو\s+رادیو|جست‌وجو\s+رادیو)\s+", re.I)
RE_PLAY_RADIO = re.compile(r"^(?:(?:پخش\s+از\s+رادیو|پخش\s+رادیو|رادیو)\s+|پخش\s+(?=نمای\s+))", re.I)
RE_ADD_RADIO = re.compile(r"^(?:افزودن\s+رادیو|اضافه\s+رادیو|ثبت\s+رادیو)\s+", re.I)
RE_DEL_RADIO = re.compile(r"^(?:حذف\s+رادیو|پاک\s+رادیو)\s+", re.I)
RE_TREBLE = re.compile(r"^(?:تریبل|تربل|شفافیت|treble)(?:\s|$)", re.I)
RE_DIGITS = re.compile(r"\d+")
RE_FLOAT = re.compile(r"\d+(?:\.\d+)?")
RE_SAFE_NAME = re.compile(r"[^A-Za-z0-9._\-\u0600-\u06FF]+")

DIV = "━━━━━━━━━━━━━━"
db = Database()

GAME_SONGS = [
    {"answer": "محسن چاوشی", "hint": "خواننده مشهور پاپ/راک ایرانی؛ خالق شهرزاد (شروع با م)"},
    {"answer": "شادمهر عقیلی", "hint": "نابغه پاپ و نوازنده ویولن و گیتار (شروع با ش)"},
    {"answer": "همایون شجریان", "hint": "خواننده سنتی و تلفیقی؛ اثر «چرا رفتی» (شروع با ه)"},
    {"answer": "حامیم", "hint": "خواننده پاپ نسل جدید با آهنگ «سفید» (شروع با ح)"},
    {"answer": "آرون افشار", "hint": "خواننده «جانم باش» و «طبیب ماهر» (شروع با آ)"},
    {"answer": "سیروان خسروی", "hint": "خواننده و تنظیم‌کننده الکترونیک پاپ؛ «دوست دارم زندگی رو» (شروع با س)"},
    {"answer": "بهنام بانی", "hint": "خواننده «عاشقم کرده» و «قرص قمر» (شروع با ب)"},
    {"answer": "رضا بهرام", "hint": "خواننده «از عشق بگو» و «دیوانه» (شروع با ر)"},
    {"answer": "علیرضا طلیسچی", "hint": "خواننده «آخرش قشنگه» و «پاقدم» (شروع با ع)"},
    {"answer": "معین", "hint": "خواننده کلاسیک پاپ ایرانی؛ «اصفهان» و «طلوع» (شروع با م)"},
    {"answer": "سیاوش قمیشی", "hint": "آهنگساز و خواننده سبک خاص ترنس و پاپ؛ «بارون» (شروع با س)"},
    {"answer": "محسن یگانه", "hint": "خواننده «بهت قول میدم» و «رگ خواب» (شروع با م)"},
]


class PlayerState:
    def __init__(self):
        self.queue = []
        self.history = []
        self.current = None
        self.paused = False
        self.repeat = "off"  # off | track | list
        self.shuffle = False
        self.volume = 100
        self.speed = 1.0
        self.bass = 0
        self.treble = 0
        self.quality = 320
        self.position = 0.0
        self.voice_chat_id = None
        self.vc_conn = None
        self.last_search = {}
        self.last_search_meta = {}
        self.game = {"active": False, "rounds_left": 0, "round_num": 0, "total_rounds": 0, "answer": None, "hint": None, "used": []}


PLAYERS = {}
FX_LOCKS = {}
ACTIVE_TASKS = {}
BG_TASKS = set()
BOT_SENT_IDS = deque(maxlen=500)
DOWNLOAD_HARD_TIMEOUT = int(os.getenv("DOWNLOAD_HARD_TIMEOUT", "50") or 50)
HTTP_SERVER_PORT = int(os.getenv("PORT", 8080) or 8080)
BOT_START_TS = time.time()
HEALTH_STATE = {"poll_ok": True, "last_poll_ts": BOT_START_TS, "errors": 0}
RADIO_RELAYS = {}
RADIO_RELAYS_LOCK = threading.Lock()


def register_radio_relay(relay):
    token = hashlib.sha1(f"{time.time_ns()}-{random.random()}".encode("utf-8")).hexdigest()[:16]
    with RADIO_RELAYS_LOCK:
        RADIO_RELAYS[token] = relay
    return token


def unregister_radio_relay(token):
    if not token:
        return
    with RADIO_RELAYS_LOCK:
        relay = RADIO_RELAYS.pop(token, None)
    if relay is not None:
        try:
            relay.stop()
        except Exception:
            pass


def get_player(chat_guid):
    key = str(chat_guid or "__default__")
    p = PLAYERS.get(key)
    if p is None:
        p = PlayerState()
        PLAYERS[key] = p
    return p


def get_fx_lock(chat_guid):
    key = str(chat_guid or "__default__")
    lock = FX_LOCKS.get(key)
    if lock is None:
        lock = asyncio.Lock()
        FX_LOCKS[key] = lock
    return lock


def _chat_hash(chat_guid):
    return hashlib.sha1(str(chat_guid or "default").encode("utf-8", errors="ignore")).hexdigest()[:10]


def _track_bg_task(coro):
    task = asyncio.create_task(coro)
    BG_TASKS.add(task)
    task.add_done_callback(BG_TASKS.discard)
    return task


def _remember_bot_msg(sent):
    if not sent:
        return None
    mid = None
    if isinstance(sent, dict):
        mid = sent.get("message_id") or (sent.get("message_update") or {}).get("message_id")
    else:
        mid = getattr(sent, "message_id", None)
        if not mid:
            d = to_plain_dict(sent) or {}
            mid = d.get("message_id") or (d.get("message_update") or {}).get("message_id")
    if mid:
        BOT_SENT_IDS.append(str(mid))
    return mid


# ==================== ابزارهای کمکی ====================
def is_creator(user_guid):
    try:
        return db.is_creator(user_guid)
    except Exception:
        return False


def is_owner(user_guid):
    try:
        return db.is_owner(user_guid)
    except Exception:
        return False


def fa_to_en_digits(text):
    return str(text or "").translate(str.maketrans("۰۱۲۳۴۵۶۷۸۹يك", "0123456789یک"))


def en_to_fa_digits(text):
    return str(text or "").translate(str.maketrans("0123456789", "۰۱۲۳۴۵۶۷۸۹"))


def _norm_answer(text):
    return re.sub(r"\s+", " ", fa_to_en_digits(text).strip().lower()).replace("آ", "ا")


def format_time(seconds):
    m, s = divmod(max(0, int(seconds or 0)), 60)
    return f"{m:02d}:{s:02d}"


def is_youtube_url(text):
    return bool(RE_YT_URL.search(text or ""))


def is_spotify_url(text):
    return bool(RE_SP_URL.search(text or ""))


def extract_first_url(text):
    m = RE_FIRST_URL.search(text or "")
    if not m:
        return None
    raw = m.group(0).strip()
    return re.sub(r"^https?://", lambda x: x.group(0).lower(), raw, flags=re.I)


def _safe_filename(name, fallback="audio.mp3"):
    raw = Path(str(name or "").replace("\\", "/")).name
    cleaned = RE_SAFE_NAME.sub("_", raw).strip("._ ")
    return cleaned[:100] if cleaned else fallback


def _clean_display_filename(title, fallback="Music"):
    """ساخت نام تمیز و خوانا برای فایل ارسالی در چت (بدون پیشوند سیستمی و با حفظ فاصله‌ها)."""
    raw = str(title or "").replace("\\", " ").replace("/", " ")
    raw = re.sub(r'[<>:"|?*\x00-\x1f]+', " ", raw)
    raw = re.sub(r"\s+", " ", raw).strip(" ._")
    if raw.lower().endswith(".mp3"):
        raw = raw[:-4].strip(" ._")
    return (raw[:90] if raw else fallback) + ".mp3"


def _split_artist_title(full_title):
    """جداسازی خواننده و عنوان آهنگ برای ثبت در تگ ID3 فایل ارسالی (حذف «هنرمند ناشناس»)."""
    clean = re.sub(r"\s+", " ", str(full_title or "").strip())
    default_artist = os.getenv("CHANNEL_ID", "").strip() or os.getenv("CREATOR_NAME", "").strip() or "Music Bot"
    for sep in (" - ", " – ", " — ", " | "):
        if sep in clean:
            left, right = [x.strip() for x in clean.split(sep, 1)]
            if left and right:
                return left[:80], right[:120]
    return default_artist[:80], (clean[:120] or "Music")


def _tag_mp3_copy_fast(src_path, dst_path, title):
    """ثبت سریع تگ ID3 (عنوان و خواننده) با Stream Copy بدون Re-encode (زیر ۵۰ میلی‌ثانیه)."""
    artist_tag, title_tag = _split_artist_title(title)
    if shutil.which("ffmpeg"):
        cmd = [
            "ffmpeg", "-y", "-nostdin", "-hide_banner", "-loglevel", "error",
            "-i", str(src_path),
            "-map", "0:a:0", "-c:a", "copy",
            "-id3v2_version", "3",
            "-metadata", f"title={title_tag}",
            "-metadata", f"artist={artist_tag}",
            str(dst_path),
        ]
        try:
            proc = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=12)
            if proc.returncode == 0 and os.path.isfile(dst_path) and os.path.getsize(dst_path) > 1024:
                return dst_path
        except Exception:
            pass
    try:
        os.link(src_path, dst_path)
    except OSError:
        shutil.copy2(src_path, dst_path)
    return dst_path


def to_plain_dict(obj):
    if isinstance(obj, dict):
        return obj
    if hasattr(obj, "to_dict"):
        td = getattr(obj, "to_dict")
        return td() if callable(td) else td
    if hasattr(obj, "original_update") and isinstance(obj.original_update, dict):
        return obj.original_update
    return None


def find_key_recursive(data, target_keys):
    if isinstance(data, dict):
        for k in target_keys:
            val = data.get(k)
            if isinstance(val, str) and val.strip():
                return val.strip()
        for v in data.values():
            found = find_key_recursive(v, target_keys)
            if found:
                return found
    elif isinstance(data, list):
        for item in data:
            found = find_key_recursive(item, target_keys)
            if found:
                return found
    return None


def extract_voice_chat_id(res):
    if not res:
        return None
    target_keys = ("group_voice_chat_id", "voice_chat_id")
    data = to_plain_dict(res)
    if isinstance(data, dict):
        found = find_key_recursive(data, target_keys)
        if found:
            return found
    for attr in target_keys:
        val = getattr(res, attr, None)
        if isinstance(val, str) and val.strip():
            return val.strip()
    return None


async def run_download_with_timeout(fn, *args, timeout=None):
    """اجرای دانلود در ترد جداگانه با سقف انتظار قطعی."""
    task = asyncio.create_task(asyncio.to_thread(fn, *args))
    limit = float(timeout or DOWNLOAD_HARD_TIMEOUT)
    try:
        return await asyncio.wait_for(task, timeout=limit)
    except asyncio.TimeoutError as exc:
        task.cancel()
        raise TimeoutError(f"مهلت دانلود ({limit:g} ثانیه) تمام شد.") from exc


async def fetch_replied_message(client, chat_guid, replied_msg_id):
    if not client or not chat_guid or not replied_msg_id:
        return None
    try:
        res = await client.get_messages_by_id(chat_guid, [str(replied_msg_id)])
        d = to_plain_dict(res) or {}
        msgs = d.get("messages") or d.get("data", {}).get("messages") or []
        if msgs and isinstance(msgs[0], dict):
            return msgs[0]
    except Exception:
        pass
    try:
        res = await client.get_messages(chat_guid, max_id=None, limit=30)
        data = to_plain_dict(res) or {}
        msgs = data.get("messages") or data.get("data", {}).get("messages") or []
        for m in msgs:
            if isinstance(m, dict) and str(m.get("message_id")) == str(replied_msg_id):
                return m
    except Exception:
        pass
    return None


async def get_replied_user_guid(client, chat_guid, replied_msg):
    rmsg = await fetch_replied_message(client, chat_guid, replied_msg)
    return (rmsg.get("author_object_guid") or rmsg.get("author_guid")) if rmsg else None


def get_current_elapsed(chat_guid):
    """محاسبه دقیق موقعیت فعلی آهنگ با درنظرگرفتن مکث و سرعت پخش."""
    p = get_player(chat_guid)
    state = ACTIVE_TASKS.get(chat_guid)
    if not state:
        return float(p.position or 0.0)
    elapsed = float(state.get("accumulated", p.position or 0.0))
    if not p.paused:
        last_tick = state.get("last_tick")
        if last_tick is not None:
            elapsed += max(0.0, time.monotonic() - last_tick) * float(p.speed or 1.0)
    dur = float((p.current or {}).get("duration") or 0)
    if dur > 0:
        elapsed = min(elapsed, dur)
    return max(0.0, elapsed)


def _has_active_eq(p):
    return (
        int(p.volume) != 100
        or abs(float(p.speed) - 1.0) > 1e-3
        or int(p.bass) > 0
        or int(p.treble) > 0
        or int(p.quality) != 320
    )


def _cleanup_chat_fx_files(chat_guid, keep_file=None):
    prefix = f"fx_{_chat_hash(chat_guid)}_"
    keep_abs = os.path.abspath(keep_file) if keep_file else None
    try:
        for entry in os.scandir(DOWNLOAD_DIR):
            if entry.is_file() and entry.name.startswith(prefix):
                if keep_abs and os.path.abspath(entry.path) == keep_abs:
                    continue
                try:
                    os.remove(entry.path)
                except OSError:
                    pass
    except OSError:
        pass


# ==================== رابط کاربری (فریم‌ها، تقویم و راهنما) ====================
def _make_bar(value, max_val=100, length=6, fill="▰", empty="▱"):
    pct = max(0, min(100, int((value / max_val) * 100))) if max_val > 0 else 0
    filled = max(0, min(length, int(round((pct / 100) * length))))
    return fill * filled + empty * (length - filled), pct


def _make_timeline(elapsed, duration, length=10):
    if not duration or duration <= 0:
        return "━━●───────", 0
    ratio = max(0.0, min(1.0, elapsed / duration))
    pct = int(round(ratio * 100))
    pos = min(length - 1, int(round(ratio * (length - 1))))
    return ("━" * pos) + "●" + ("─" * (length - 1 - pos)), pct


def build_progress_text(title, source, elapsed, duration, status="در حال پخش ▶️", chat_guid=None):
    p = get_player(chat_guid)
    prog_bar, pct = _make_timeline(elapsed, duration, length=10)
    vol_val = int(p.volume)
    vol_bar, _ = _make_bar(min(vol_val, 100))
    bass_bar, bass_pct = _make_bar(p.bass)
    treble_bar, treble_pct = _make_bar(p.treble)

    repeat_fa = {"off": "خاموش", "track": "تک‌آهنگ", "list": "لیست"}.get(p.repeat, "خاموش")
    queue_len = len(p.queue)
    speed = p.speed
    quality = p.quality
    is_radio = bool((p.current or {}).get("is_radio")) or "radio" in str(source).lower() or "رادیو" in str(source)
    is_8d = "8d" in str(source).lower() or "(8d)" in str(title).lower()
    badge = "Live Radio 📻" if is_radio else ("8D Surround 🎧" if is_8d else "Hi-Fi Stereo 🎵")
    channel = os.getenv("CHANNEL_ID", "").strip()
    ch_line = f"\n📢 کانال رسمی: {channel}" if channel else ""
    dur_label = format_time(duration) if duration and duration > 0 else "LIVE"
    timeline_line = (
        f"{format_time(elapsed)} {prog_bar} 🔴 LIVE"
        if (is_radio and not duration)
        else f"{format_time(elapsed)} {prog_bar} {dur_label} ({pct}%)"
    )

    return (
        f"🎧 𝗡𝗼𝘄 𝗣𝗹𝗮𝘆𝗶𝗻𝗴\n"
        f"{DIV}\n"
        f"🎼 {title}\n"
        f"◉ وضعیت: {status}\n"
        f"◉ منبع: {source} • {badge}\n"
        f"◉ خروجی: {quality}k • 48kHz • {speed}x\n"
        f"◉ صف: {queue_len} آهنگ | تکرار: {repeat_fa}\n"
        f"{DIV}\n"
        f"🔊 ولوم: {vol_bar} {vol_val}%\n"
        f"🥁 بیس: {bass_bar} {bass_pct}%\n"
        f"✨ تریبل: {treble_bar} {treble_pct}%\n"
        f"{DIV}\n"
        f"{timeline_line}\n"
        f"⇄   ◃◃   ||   ▹▹   ↻"
        f"{ch_line}"
    )


def gregorian_to_jalali(gy, gm, gd):
    g_d_m = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    gy2 = gy + 1 if gm > 2 else gy
    days = 355666 + (365 * gy) + ((gy2 + 3) // 4) - ((gy2 + 99) // 100) + ((gy2 + 399) // 400) + gd + g_d_m[gm - 1]
    jy = -1595 + (33 * (days // 12053))
    days %= 12053
    jy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        jy += (days - 1) // 365
        days = (days - 1) % 365
    if days < 186:
        jm, jd = 1 + (days // 31), 1 + (days % 31)
    else:
        jm, jd = 7 + ((days - 186) // 30), 1 + ((days - 186) % 30)
    return jy, jm, jd


def to_jalali_str(ts):
    if not ts:
        return "ثبت نشده"
    lt = time.localtime(ts)
    jy, jm, jd = gregorian_to_jalali(lt.tm_year, lt.tm_mon, lt.tm_mday)
    return f"{jy:04d}/{jm:02d}/{jd:02d}"


def build_subscription_text(chat_guid):
    info = db.get_group_charge_info(chat_guid) if chat_guid else {"exp": 0, "remaining_sec": 0, "installed_at": None, "last_charge_at": None}
    rem_sec = info["remaining_sec"]
    rem_days = int(rem_sec // 86400)
    rem_str = "کمتر از ۱ روز" if (rem_sec > 0 and rem_days == 0) else f"{rem_days} روز"
    status_str = "🔴 منقضی شده" if rem_sec <= 0 else "🟠 نزدیک به انقضا" if rem_sec <= 3 * 86400 else "🟢 فعال"

    creator_name = os.getenv("CREATOR_NAME", "مهدی").strip()
    renew_id = os.getenv("RENEW_ID", "ثبت نشده").strip()
    channel_id = os.getenv("CHANNEL_ID", "ثبت نشده").strip()

    return (
        f"💳 𝗦𝘂𝗯𝘀𝗰𝗿𝗶𝗽𝘁𝗶𝗼𝗻\n"
        f"{DIV}\n"
        f"◉ وضعیت: {status_str}\n"
        f"◉ اعتبار: {rem_str}\n"
        f"◉ انقضا: {to_jalali_str(info['exp'])}\n"
        f"{DIV}\n"
        f"◉ تاریخ نصب: {to_jalali_str(info['installed_at'])}\n"
        f"◉ آخرین شارژ: {to_jalali_str(info['last_charge_at'])}\n"
        f"◉ سازنده: {creator_name}\n"
        f"◉ تمدید: {renew_id}\n"
        f"◉ کانال: {channel_id}\n"
        f"{DIV}\n"
        f"🆔 گوید گروه:\n{chat_guid or 'نامشخص'}"
    )


HELP_TEXT = f"""🎧 𝗠𝘂𝘀𝗶𝗰 𝗕𝗼𝘁 • راهنمای دستورات
{DIV}
🎵 جست‌وجو و پخش
┊ پخش + نام یا لینک
┊ افزودن به صف + نام یا لینک (یا ریپلای)
┊ پخش یوتیوب + نام / لینک
┊ پخش اسپاتیفای + نام / لینک
┊ پخش گوگل + نام / لینک
┊ پخش 8D / پخش هشت بعدی + نام آهنگ
┊ پخش (ریپلای روی فایل یا لینک)
┊ سرچ / سرچ آهنگ + نام آهنگ (صفحه N)
┊ سرچ هشت بعدی / سرچ 8D + نام آهنگ
┊ صفحه بعد / صفحه قبل (صفحه‌بندی سرچ)
┊ سرچ یوتیوب + نام آهنگ
┊ سرچ گوگل + نام آهنگ
┊ سرچ دیزر / آیتونز + نام
┊ موزیک رندوم | ارسال عدد نتیجه
┊ فایل آهنگ روشن / خاموش

⏯ کنترل پخش
┊ مکث | ادامه | توقف
┊ بعدی | قبلی | از اول
┊ جلو / عقب + ثانیه
┊ صف پخش | تاریخچه پخش
┊ حذف از صف + شماره | پاک کردن صف
┊ پخش تصادفی
┊ تکرار آهنگ | تکرار لیست | لغو تکرار

🎚 اکولایزر و صدا
┊ ولوم + عدد (1 تا 200)
┊ سرعت + عدد (0.5 تا 5)
┊ بیس / تریبل + عدد (0 تا 100)
┊ کیفیت + 128 / 192 / 256 / 320
┊ ریست صدا

📻 رادیو آنلاین (۱۰۴ شبکه صداوسیما + خارجی)
┊ لیست رادیو (۱۰۴ شبکه) | رادیو استانی | رادیو نما | رادیو فارسی آنلاین | رادیو خارجی
┊ سرچ رادیو + نام یا ژانر (جوان، ورزش، لوفای...)
┊ پخش رادیو + شماره (۱ تا ۱۰۴) / نام / لینک (یا ریپلای)
┊ افزودن رادیو نام ایستگاه | لینک (ادمین)
┊ حذف رادیو + نام یا شماره (ادمین)

🎤 ویس‌چت
┊ کال | جوین | خروج | قطع کال

📁 لیست شخصی و مسابقه
┊ لیست 1 تا 3 (ریپلای) | پخش لیست 1 تا 3
┊ نمایش لیست | پاک لیست + شماره
┊ شروع مسابقه + تعداد راند | راهنمایی
┊ امتیاز مسابقه | پایان مسابقه

⚙️ اطلاعات و مدیریت
┊ وضعیت | اشتراک | پینگ | مقام من
┊ روشن | خاموش | تغییر وضعیت
┊ تنظیم تارگت | حذف تارگت | تارگت من
┊ ادمین / لغو ادمین | لیست ادمین
┊ ویژه / حذف ویژه | لیست ویژه"""


# ==================== موتور پخش و کنترل ویس‌چت ====================
async def _close_vc_conn(vc_conn):
    if not vc_conn:
        return
    for method_name in ("stop", "leave", "close", "disconnect"):
        method = getattr(vc_conn, method_name, None)
        if callable(method):
            try:
                res = method()
                if asyncio.iscoroutine(res):
                    await res
            except Exception:
                pass


async def _try_vc_method(vc_conn, names):
    if not vc_conn:
        return False
    for name in names:
        method = getattr(vc_conn, name, None)
        if callable(method):
            try:
                res = method()
                if asyncio.iscoroutine(res):
                    await res
                return True
            except Exception:
                pass
    return False


async def _send_audio_background(client, chat_guid, file_path, title):
    """ارسال غیرمسدودکننده فایل MP3 با نام تمیز خود آهنگ و تگ ID3 واقعی (بدون پیشوند send_ و بدون هنرمند ناشناس)."""
    src_path = str(file_path)
    temp_dir = None
    try:
        await asyncio.sleep(2.0)
        if not os.path.isfile(src_path):
            return
        os.makedirs(DOWNLOAD_DIR, exist_ok=True)
        temp_dir = tempfile.mkdtemp(prefix="snd_", dir=DOWNLOAD_DIR)
        clean_name = _clean_display_filename(title, fallback="Music")
        upload_path = os.path.join(temp_dir, clean_name)
        await asyncio.to_thread(_tag_mp3_copy_fast, src_path, upload_path, title)
        sent = await asyncio.wait_for(
            client.send_music(chat_guid, upload_path, caption=f"🎵 {title}"),
            timeout=30,
        )
        _remember_bot_msg(sent)
    except asyncio.TimeoutError:
        print("Send Music Timeout (messenger CDN unreachable from server IP)", flush=True)
    except Exception as send_err:
        print("Send Music Error:", send_err, flush=True)
    finally:
        if temp_dir and os.path.isdir(temp_dir):
            shutil.rmtree(temp_dir, ignore_errors=True)


def _cleanup_radio_resources(proc=None, cleanup_paths=None, prefetch_task=None, relay_token=None):
    if relay_token:
        unregister_radio_relay(relay_token)
    if prefetch_task and not prefetch_task.done():
        try:
            prefetch_task.cancel()
        except Exception:
            pass
    if proc is not None:
        try:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=2)
                except Exception:
                    proc.kill()
        except Exception:
            pass
    for path in (cleanup_paths or ()):
        if path and os.path.exists(path):
            try:
                os.unlink(path)
            except OSError:
                pass


async def _prefetch_next_radio_chunk(chat_guid, stream_url, dest_path, seconds, volume, bass, treble, bitrate):
    """ضبط پس‌زمینه قطعه بعدی رادیو در حین پخش قطعه فعلی برای جابه‌جایی بدون مکث."""
    try:
        await asyncio.wait_for(
            asyncio.to_thread(
                capture_radio_buffer,
                stream_url,
                dest_path,
                seconds,
                volume,
                bass,
                treble,
                bitrate,
            ),
            timeout=float(seconds) + 22.0,
        )
        return dest_path if (os.path.exists(dest_path) and os.path.getsize(dest_path) > 1024) else None
    except asyncio.CancelledError:
        _cleanup_radio_resources(None, [dest_path])
        raise
    except Exception:
        _cleanup_radio_resources(None, [dest_path])
        return None


async def _on_track_finished(client, chat_guid, reply, finished_track, prefetched_task=None, prefetched_path=None):
    """مدیریت خودکار ادامه رادیو بافرشده (با استفاده از پیش‌ضبط پس‌زمینه)، تکرار آهنگ، تکرار لیست، شافل و صف."""
    p = get_player(chat_guid)
    if finished_track and finished_track.get("is_radio") and finished_track.get("radio_buffered") and finished_track.get("url"):
        ready_file = None
        if prefetched_task is not None:
            try:
                ready_file = await asyncio.wait_for(prefetched_task, timeout=20)
            except Exception:
                ready_file = None
        if not ready_file and prefetched_path and os.path.exists(prefetched_path) and os.path.getsize(prefetched_path) > 1024:
            ready_file = prefetched_path
        await play_radio_stream(
            client,
            chat_guid,
            reply,
            finished_track["url"],
            finished_track.get("title") or "رادیو زنده",
            genre=finished_track.get("genre") or "",
            country=finished_track.get("country") or "",
            force_relay=True,
            announce_card=False,
            prefetched_file=ready_file,
        )
        return
    if p.repeat == "track" and finished_track and finished_track.get("file") and os.path.exists(finished_track["file"]):
        await play_track_file(
            client, chat_guid, reply,
            finished_track["file"],
            finished_track.get("title") or "تکرار",
            finished_track.get("duration") or 0,
            source=finished_track.get("source") or "Repeat",
            record_history=False,
            send_file=False,
        )
        return

    if p.repeat == "list" and finished_track and finished_track.get("file") and os.path.exists(finished_track["file"]):
        p.queue.append(dict(finished_track))

    while p.queue:
        idx = random.randrange(len(p.queue)) if p.shuffle else 0
        nxt = p.queue.pop(idx)
        if nxt.get("file") and os.path.exists(nxt["file"]):
            await play_track_file(
                client, chat_guid, reply,
                nxt["file"],
                nxt.get("title") or "بعدی",
                nxt.get("duration") or 0,
                source=nxt.get("source") or "Queue",
                record_history=True,
            )
            return


async def live_progress_updater(client, chat_guid, reply, message_id, title, source, duration, base_offset=0):
    p = get_player(chat_guid)
    finished_track = dict(p.current) if p.current else None
    _init_is_radio = bool((finished_track or {}).get("is_radio"))
    last_rendered = build_progress_text(
        title,
        source,
        base_offset,
        0 if _init_is_radio else duration,
        status=("پخش زنده رادیو 📻" if _init_is_radio else "در حال پخش ▶️"),
        chat_guid=chat_guid,
    )
    try:
        while True:
            state = ACTIVE_TASKS.get(chat_guid)
            if not state:
                break

            now_mono = time.monotonic()
            if not p.paused:
                dt = max(0.0, now_mono - state["last_tick"])
                state["accumulated"] += dt * float(p.speed or 1.0)
            state["last_tick"] = now_mono
            elapsed = state["accumulated"]

            is_live_radio = bool((finished_track or {}).get("is_radio"))
            if duration and elapsed >= duration:
                if not is_live_radio:
                    final_text = build_progress_text(title, source, duration, duration, status="پایان پخش ✅", chat_guid=chat_guid)
                    if final_text != last_rendered and message_id:
                        try:
                            await client.edit_message(chat_guid, message_id, final_text)
                        except Exception:
                            pass
                ACTIVE_TASKS.pop(chat_guid, None)
                await _close_vc_conn(state.get("player") or p.vc_conn)
                pf_task = state.get("radio_prefetch_task")
                pf_path = state.get("radio_prefetch_path")
                _cleanup_radio_resources(
                    state.get("radio_proc"),
                    state.get("radio_cleanup"),
                    prefetch_task=None,
                    relay_token=state.get("radio_relay_token"),
                )
                p.vc_conn = None
                p.current = None
                p.paused = False
                p.position = 0.0
                if finished_track and not is_live_radio:
                    p.history.append(finished_track)
                    if len(p.history) > 50:
                        del p.history[:-50]
                _track_bg_task(_on_track_finished(client, chat_guid, reply, finished_track, prefetched_task=pf_task, prefetched_path=pf_path))
                break

            status_lbl = "توقف موقت ⏸" if p.paused else ("پخش زنده رادیو 📻" if is_live_radio else "در حال پخش ▶️")
            shown_dur = 0 if is_live_radio else duration
            text = build_progress_text(title, source, elapsed, shown_dur, status=status_lbl, chat_guid=chat_guid)
            if text != last_rendered and message_id:
                try:
                    await client.edit_message(chat_guid, message_id, text)
                    last_rendered = text
                except Exception:
                    pass
            base_sleep = 20.0 if (is_live_radio and not duration) else 5.0
            if duration and not p.paused:
                remaining_sec = max(0.25, (duration - elapsed) / max(0.5, float(p.speed or 1.0)))
                await asyncio.sleep(min(base_sleep, remaining_sec))
            else:
                await asyncio.sleep(base_sleep)
    except asyncio.CancelledError:
        elapsed = get_current_elapsed(chat_guid)
        stopped_text = build_progress_text(title, source, elapsed, duration, status="متوقف شد ⏹", chat_guid=chat_guid)
        if stopped_text != last_rendered and message_id:
            try:
                await client.edit_message(chat_guid, message_id, stopped_text)
            except Exception:
                pass
        raise


async def stop_playback(chat_guid, record_history=False):
    p = get_player(chat_guid)
    prev_track = dict(p.current) if p.current else None
    state = ACTIVE_TASKS.pop(chat_guid, None)
    if not state:
        await _close_vc_conn(p.vc_conn)
        p.vc_conn = None
        p.current = None
        p.paused = False
        p.position = 0.0
        if record_history and prev_track:
            p.history.append(prev_track)
            if len(p.history) > 50:
                del p.history[:-50]
        return False

    progress_task = state.get("progress_task")
    if progress_task and not progress_task.done() and progress_task is not asyncio.current_task():
        progress_task.cancel()
        try:
            await progress_task
        except asyncio.CancelledError:
            pass

    await _close_vc_conn(state.get("player") or p.vc_conn)
    extra_clean = list(state.get("radio_cleanup") or [])
    if state.get("radio_prefetch_path"):
        extra_clean.append(state["radio_prefetch_path"])
    _cleanup_radio_resources(state.get("radio_proc"), extra_clean, prefetch_task=state.get("radio_prefetch_task"), relay_token=state.get("radio_relay_token"))
    p.vc_conn = None
    p.current = None
    p.paused = False
    p.position = 0.0
    if record_history and prev_track:
        p.history.append(prev_track)
        if len(p.history) > 50:
            del p.history[:-50]
    return True


async def restart_with_effects(client, chat_guid, reply, explicit_seek=None):
    """اعمال آنی اکولایزر یا جابه‌جایی زمان روی آهنگ در حال پخش با قفل اختصاصی هر گروه."""
    p = get_player(chat_guid)
    if p.current and p.current.get("is_radio") and p.current.get("url"):
        cur = dict(p.current)
        return await play_radio_stream(
            client,
            chat_guid,
            reply,
            cur["url"],
            cur.get("title") or "رادیو زنده",
            genre=cur.get("genre") or "",
            country=cur.get("country") or "",
            force_relay=True,
            announce_card=False,
        )
    async with get_fx_lock(chat_guid):
        if not p.current or not p.current.get("file"):
            return False
        orig_file = p.current["file"]
        if not os.path.exists(orig_file) or not client or not chat_guid:
            return False

        state = ACTIVE_TASKS.get(chat_guid, {})
        duration = int(p.current.get("duration") or 0)
        if explicit_seek is not None:
            seek_sec = max(0, int(explicit_seek))
        else:
            seek_sec = max(0, int(get_current_elapsed(chat_guid)))
        if duration > 1:
            seek_sec = min(seek_sec, duration - 1)

        fx_file = os.path.join(DOWNLOAD_DIR, f"fx_{_chat_hash(chat_guid)}_{int(time.time() * 1000)}.mp3")
        try:
            await asyncio.to_thread(
                apply_audio_effects,
                orig_file,
                fx_file,
                volume=p.volume,
                speed=p.speed,
                bass=p.bass,
                treble=p.treble,
                seek_sec=seek_sec,
                bitrate=f"{p.quality}k",
            )
        except Exception as fx_err:
            await reply(f"✕ خطا در پردازش افکت صوتی: {fx_err}")
            return False

        if not os.path.exists(fx_file) or os.path.getsize(fx_file) <= 1024:
            await reply("✕ خطا در پردازش افکت صوتی.")
            return False

        # اگر در حین پردازش FFmpeg پخش متوقف شده باشد، از شروع مجدد جلوگیری می‌کنیم
        if not p.current or p.current.get("file") != orig_file:
            _cleanup_chat_fx_files(chat_guid)
            return False

        old_task = state.get("progress_task")
        if old_task and not old_task.done():
            old_task.cancel()
            try:
                await old_task
            except asyncio.CancelledError:
                pass

        await _close_vc_conn(state.get("player") or p.vc_conn)
        p.position = float(seek_sec)
        p.paused = False
        try:
            p.vc_conn = await asyncio.wait_for(
                client.voice_chat_player(chat_guid, Path(fx_file)),
                timeout=20,
            )
        except Exception as vc_err:
            await reply(f"⚠️ خطا در اتصال مجدد به ویس‌چت پس از اعمال افکت:\n{vc_err}")
            return False

        _cleanup_chat_fx_files(chat_guid, keep_file=fx_file)

        title = p.current.get("title") or "نامشخص"
        source = p.current.get("source") or "Music"
        msg_id = state.get("msg_id")
        now_mono = time.monotonic()
        ACTIVE_TASKS[chat_guid] = {
            "player": p.vc_conn,
            "progress_task": None,
            "msg_id": msg_id,
            "start_time": time.time(),
            "last_tick": now_mono,
            "accumulated": float(seek_sec),
        }
        if msg_id:
            ACTIVE_TASKS[chat_guid]["progress_task"] = asyncio.create_task(
                live_progress_updater(client, chat_guid, reply, msg_id, title, source, duration, base_offset=seek_sec)
            )
        return True


async def play_track_file(
    client,
    chat_guid,
    reply,
    file_path,
    title,
    duration=0,
    source="Rubika",
    record_history=True,
    send_file=True,
):
    """پخش فایل آماده در ویس‌چت همراه با اعمال خودکار اکولایزر، فریم آنلاین و ارسال غیرمسدودکننده فایل."""
    p = get_player(chat_guid)
    await stop_playback(chat_guid, record_history=record_history)
    if (not duration or duration <= 0) and file_path and os.path.exists(file_path):
        duration = await asyncio.to_thread(get_audio_duration, str(file_path))

    p.position = 0.0
    p.paused = False
    p.current = {"title": title, "url": "", "duration": int(duration or 0), "file": str(file_path), "source": source}

    if not (client and file_path and os.path.exists(file_path)):
        return await reply(f"▶️ آماده پخش: {title}")

    play_path = str(file_path)
    if _has_active_eq(p):
        fx_file = os.path.join(DOWNLOAD_DIR, f"fx_{_chat_hash(chat_guid)}_{int(time.time() * 1000)}.mp3")
        try:
            await asyncio.to_thread(
                apply_audio_effects,
                str(file_path),
                fx_file,
                volume=p.volume,
                speed=p.speed,
                bass=p.bass,
                treble=p.treble,
                seek_sec=0,
                bitrate=f"{p.quality}k",
            )
            if os.path.exists(fx_file) and os.path.getsize(fx_file) > 1024:
                play_path = fx_file
                _cleanup_chat_fx_files(chat_guid, keep_file=fx_file)
        except Exception as fx_err:
            print(f"[EQ Pre-Apply Error] {fx_err}", flush=True)

    try:
        p.vc_conn = await asyncio.wait_for(
            client.voice_chat_player(chat_guid, Path(play_path)),
            timeout=20,
        )
    except Exception as vc_err:
        p.vc_conn = None
        await reply(f"⚠️ فایل آماده شد اما اتصال به ویس‌چت ناموفق بود:\n{vc_err}")
        if send_file and db.is_send_audio_enabled(chat_guid) and source != "Rubika":
            _track_bg_task(_send_audio_background(client, chat_guid, file_path, title))
        return

    sent_msg = await reply(build_progress_text(title, source, 0, duration, status="در حال پخش ▶️", chat_guid=chat_guid))
    msg_id = _remember_bot_msg(sent_msg)

    now_mono = time.monotonic()
    ACTIVE_TASKS[chat_guid] = {
        "player": p.vc_conn,
        "progress_task": None,
        "msg_id": msg_id,
        "start_time": time.time(),
        "last_tick": now_mono,
        "accumulated": 0.0,
    }
    if msg_id:
        ACTIVE_TASKS[chat_guid]["progress_task"] = asyncio.create_task(
            live_progress_updater(client, chat_guid, reply, msg_id, title, source, duration)
        )

    if send_file and db.is_send_audio_enabled(chat_guid) and source != "Rubika":
        _track_bg_task(_send_audio_background(client, chat_guid, file_path, title))


async def play_radio_stream(
    client,
    chat_guid,
    reply,
    stream_url,
    title="",
    genre="",
    country="",
    bitrate=0,
    force_relay=False,
    announce_card=True,
    prefetched_file=None,
    silent_errors=False,
):
    """پخش زنده رادیو بدون قفل‌شدن (استریم مستقیم -> بافر دوگانه سریع با پیش‌ضبط پس‌زمینه)."""
    p = get_player(chat_guid)
    prev_msg_id = (ACTIVE_TASKS.get(chat_guid) or {}).get("msg_id") if not announce_card else None
    await stop_playback(chat_guid, record_history=False)

    final_url = stream_url
    icy_name = ""
    if not prefetched_file:
        try:
            resolved = await asyncio.wait_for(
                asyncio.to_thread(resolve_radio_stream, stream_url),
                timeout=10,
            )
            final_url = resolved.get("url") or stream_url
            icy_name = resolved.get("icy_name") or ""
        except Exception as err:
            if not silent_errors:
                await reply(f"✕ خطا در اتصال به ایستگاه رادیو:\n{err}")
            return False

    display_title = (title or icy_name or urllib.parse.urlparse(final_url).netloc or "رادیو زنده").strip()
    source_lbl = f"Radio ({genre})" if genre else "Radio"

    p.position = 0.0
    p.paused = False
    p.current = {
        "title": display_title,
        "url": final_url,
        "duration": 0,
        "file": "",
        "source": source_lbl,
        "is_radio": True,
        "genre": genre,
        "country": country,
        "radio_buffered": False,
    }

    if not client:
        if announce_card:
            await reply(f"📻 آماده پخش زنده: {display_title}")
        return True

    eq_active = (
        int(p.volume) != 100
        or int(p.bass) > 0
        or int(p.treble) > 0
    )
    radio_br = RADIO_BITRATE if int(p.quality) == 320 else f"{min(int(p.quality), 192)}k"
    vc_conn = None
    radio_relay_token = None
    radio_cleanup = []
    radio_prefetch_task = None
    radio_prefetch_path = None
    mode_duration = 0
    last_err = None

    # لایه ۱ (اصلی و بدون قطع‌ووصلی): رله محلی HTTP با بافر حافظه‌ای (Jitter Buffer ~۴ ثانیه) و اتصال مجدد خودکار
    if not prefetched_file and shutil.which("ffmpeg"):
        relay = None
        token = None
        try:
            relay = RadioRelayStream(
                final_url,
                volume=p.volume,
                bass=p.bass,
                treble=p.treble,
                bitrate=radio_br,
            )
            await asyncio.wait_for(asyncio.to_thread(relay.start, 9.0), timeout=11.0)
            token = register_radio_relay(relay)
            local_url = f"http://127.0.0.1:{HTTP_SERVER_PORT}/radio/{token}.mp3"
            vc_conn = await asyncio.wait_for(
                client.voice_chat_player(chat_guid, local_url),
                timeout=14,
            )
            radio_relay_token = token
        except Exception as err:
            last_err = err
            if token:
                unregister_radio_relay(token)
            elif relay is not None:
                relay.stop()
            vc_conn = None

    # لایه ۲: استریم مستقیم HTTP/HTTPS (در صورت نبود ffmpeg یا عدم دسترسی به رله محلی)
    if vc_conn is None and not force_relay and not eq_active and not prefetched_file:
        try:
            vc_conn = await asyncio.wait_for(
                client.voice_chat_player(chat_guid, final_url),
                timeout=12,
            )
        except Exception as err:
            last_err = err
            vc_conn = None

    # لایه ۳: بافر دوگانه هم‌تراز (فقط اگر نسخه rubpy فقط فایل لوکال بپذیرد)
    if vc_conn is None:
        os.makedirs(DOWNLOAD_DIR, exist_ok=True)
        buf_path = prefetched_file or os.path.join(DOWNLOAD_DIR, f"radiobuf_{_chat_hash(chat_guid)}_{int(time.time() * 1000)}.mp3")
        try:
            if not prefetched_file:
                if announce_card and not silent_errors:
                    await reply(f"📻 ایستگاه «{display_title}» متصل شد؛ آماده‌سازی بافر زنده ({RADIO_START_BUFFER_SECONDS} ثانیه) ...")
                await asyncio.wait_for(
                    asyncio.to_thread(
                        capture_radio_buffer,
                        final_url,
                        buf_path,
                        RADIO_START_BUFFER_SECONDS,
                        p.volume,
                        p.bass,
                        p.treble,
                        radio_br,
                    ),
                    timeout=float(RADIO_START_BUFFER_SECONDS) + 20.0,
                )
            vc_conn = await asyncio.wait_for(
                client.voice_chat_player(chat_guid, Path(buf_path)),
                timeout=15,
            )
            radio_cleanup.append(buf_path)
            p.current["file"] = buf_path
            p.current["radio_buffered"] = True
            mode_duration = await asyncio.to_thread(get_audio_duration, buf_path) or RADIO_START_BUFFER_SECONDS
            p.current["duration"] = mode_duration

            # مدت قطعه بعدی هم‌تراز و کمی کوتاه‌تر/مساوی با قطعه فعلی تا قبل از اتمام آماده شود
            next_dur = min(RADIO_BUFFER_SECONDS, max(15, int(mode_duration)))
            next_path = os.path.join(DOWNLOAD_DIR, f"radiobuf_{_chat_hash(chat_guid)}_next_{int(time.time() * 1000)}.mp3")
            radio_prefetch_path = next_path
            radio_prefetch_task = _track_bg_task(
                _prefetch_next_radio_chunk(
                    chat_guid,
                    final_url,
                    next_path,
                    next_dur,
                    p.volume,
                    p.bass,
                    p.treble,
                    radio_br,
                )
            )
        except Exception as err:
            last_err = err
            _cleanup_radio_resources(None, [buf_path], prefetch_task=radio_prefetch_task)
            radio_prefetch_task = None
            radio_prefetch_path = None
            vc_conn = None

    if vc_conn is None:
        p.current = None
        p.vc_conn = None
        if not silent_errors:
            await reply(f"⚠️ اتصال به ویس‌چت برای پخش رادیو ناموفق بود:\n{last_err}")
        return False

    p.vc_conn = vc_conn
    msg_id = prev_msg_id
    if announce_card or not msg_id:
        sent_msg = await reply(
            build_progress_text(display_title, source_lbl, 0, 0, status="پخش زنده رادیو 📻", chat_guid=chat_guid)
        )
        msg_id = _remember_bot_msg(sent_msg)

    now_mono = time.monotonic()
    ACTIVE_TASKS[chat_guid] = {
        "player": p.vc_conn,
        "progress_task": None,
        "msg_id": msg_id,
        "start_time": time.time(),
        "last_tick": now_mono,
        "accumulated": 0.0,
        "radio_proc": None,
        "radio_relay_token": radio_relay_token,
        "radio_cleanup": radio_cleanup,
        "radio_prefetch_task": radio_prefetch_task,
        "radio_prefetch_path": radio_prefetch_path,
    }
    if msg_id or mode_duration > 0:
        ACTIVE_TASKS[chat_guid]["progress_task"] = asyncio.create_task(
            live_progress_updater(client, chat_guid, reply, msg_id, display_title, source_lbl, mode_duration)
        )
    return True


def _format_radio_list_lines(header, stations):
    lines = [header, DIV]
    for st in stations:
        extra = []
        if st.get("genre"):
            extra.append(st["genre"])
        if st.get("bitrate"):
            extra.append(f"{st['bitrate']}k")
        suffix = f" ({' • '.join(extra)})" if extra else ""
        lines.append(f"{st['id']}. {st['title']}{suffix}")
    lines.append(f"{DIV}\n💡 برای پخش زنده، شماره ایستگاه را ارسال کنید.")
    return "\n".join(lines)


def _format_irib_list_lines(stations, header="◄ لیست رادیو 〔 📻 〕"):
    lines = [header, ""]
    for st in stations:
        num_fa = en_to_fa_digits(st["id"])
        lines.append(f"⁍ {num_fa}. {st['title']}")
    lines.append("\n💡 برای پخش زنده، شماره ایستگاه یا «پخش رادیو + نام/شماره» را ارسال کنید.")
    return "\n".join(lines)


async def play_irib_station(client, chat_guid, reply, station, silent_errors=False):
    """پخش زنده هر یک از ۱۰۴ شبکه رادیو و رادیو نما (ابتدا اتصال فوری به لینک مستقیم/پیش‌فرض، سپس آینه‌ها)."""
    title = station.get("title") or "رادیو ایران"
    genre = station.get("genre") or ("رادیو نما 📺" if station.get("kind") == "nama" else "صداوسیما 🇮🇷")
    country = station.get("country") or "Iran"

    direct_url = (station.get("url") or "").strip()
    if direct_url:
        direct_url = re.sub(r"^https?://", lambda x: x.group(0).lower(), direct_url, flags=re.I)
        ok_direct = await play_radio_stream(
            client,
            chat_guid,
            reply,
            direct_url,
            title=title,
            genre=genre,
            country=country,
            bitrate=station.get("bitrate") or 128,
            silent_errors=True,
        )
        if ok_direct:
            return True

    try:
        candidate_urls = await asyncio.wait_for(
            asyncio.to_thread(resolve_irib_station_urls, station, db.get_custom_radios()),
            timeout=14,
        )
    except Exception:
        candidate_urls = []
    if direct_url:
        candidate_urls = [u for u in candidate_urls if u != direct_url]

    if not candidate_urls:
        if not silent_errors:
            hint = "\n💡 در Railway برخی سرورهای صداوسیما روی IP خارج محدودند؛ می‌توانید متغیر RADIO_PROXY تنظیم کنید یا با «افزودن رادیو نام | لینک» لینک مستقیم ثبت کنید." if IS_RAILWAY else ""
            await reply(f"✕ لینک استریم فعالی برای «{title}» پیدا نشد.{hint}")
        return False

    urls_to_try = candidate_urls[:10]
    for idx_u, stream_u in enumerate(urls_to_try):
        is_last = idx_u == len(urls_to_try) - 1
        ok = await play_radio_stream(
            client,
            chat_guid,
            reply,
            stream_u,
            title=title,
            genre=genre,
            country=country,
            bitrate=station.get("bitrate") or 128,
            silent_errors=(not is_last) or silent_errors,
        )
        if ok:
            return True

    if not silent_errors and IS_RAILWAY and not (os.getenv("RADIO_PROXY") or os.getenv("IRAN_PROXY") or "").strip():
        await reply(
            f"ℹ️ اگر سرورهای صداوسیما روی IP خارج از کشور Railway پاسخ ندهند، "
            f"می‌توانید متغیر RADIO_PROXY (پروکسی ایران) را در Railway ست کنید "
            f"یا لینک مستقیم «{title}» را با دستور زیر ذخیره کنید:\n"
            f"افزودن رادیو {title} | لینک_استریم"
        )
    return False


def _extract_query_and_page(raw_query):
    """جداسازی شماره صفحه اختیاری (مثلاً «محسن چاوشی صفحه 2») از متن جست‌وجو."""
    q = (raw_query or "").strip()
    page = 1
    m = RE_PAGE_SUFFIX.search(q)
    if m:
        try:
            page = max(1, min(50, int(m.group(1))))
        except ValueError:
            page = 1
        q = q[: m.start()].strip()
    return q, page


def _format_music_search_lines(header, results, page=1, is_8d=False):
    page_tag = f" (صفحه {page})" if page > 1 else ""
    lines = [f"{header}{page_tag}", DIV]
    for r in results:
        meta = []
        if r.get("duration"):
            meta.append(format_time(r["duration"]))
        quals = r.get("qualities") or []
        if quals:
            meta.append("/".join(quals[:2]))
        site = (r.get("site") or "").strip()
        if site:
            meta.append(site)
        suffix = f" ({' • '.join(meta)})" if meta else ""
        lines.append(f"{r['id']}. {r['title']}{suffix}")
    action_txt = "پخش هشت‌بعدی" if is_8d else "دانلود و پخش"
    lines.append(f"{DIV}\n💡 برای {action_txt}، شماره نتیجه را ارسال کنید (یا «صفحه بعد» برای صفحه {page + 1}).")
    return "\n".join(lines)


async def _prepare_replied_track(client, chat_guid, replied_msg, reply):
    """دانلود یا جست‌وجوی پیام ریپلای‌شده و بازگرداندن دیکشنری ترک آماده پخش."""
    rmsg = await fetch_replied_message(client, chat_guid, replied_msg)
    if not rmsg:
        raise RuntimeError("پیام ریپلای‌شده دریافت نشد.")
    file_inline = rmsg.get("file_inline")
    if isinstance(file_inline, dict) and file_inline.get("file_id"):
        dl_dir = Path(DOWNLOAD_DIR)
        dl_dir.mkdir(exist_ok=True)
        orig_name = _safe_filename(file_inline.get("file_name") or f"reply_{replied_msg}.mp3", fallback=f"reply_{replied_msg}.mp3")
        raw_path = dl_dir / f"raw_{int(time.time() * 1000) % 100000}_{orig_name}"
        try:
            await client.download(file_inline, save_as=str(raw_path))
        except Exception:
            await client.download_file(file_inline, str(raw_path))
        if not raw_path.exists() or raw_path.stat().st_size == 0:
            raise RuntimeError("دانلود فایل صوتی ریپلای‌شده ناموفق بود.")
        mp3_path = dl_dir / f"reply_{_chat_hash(f'{chat_guid}:{replied_msg}')}.mp3"
        try:
            final_path = await asyncio.to_thread(convert_video_to_mp3, str(raw_path), str(mp3_path))
            try:
                if raw_path.exists() and os.path.abspath(str(raw_path)) != os.path.abspath(final_path):
                    raw_path.unlink()
            except OSError:
                pass
        except Exception:
            final_path = str(raw_path)
        dur = int(file_inline.get("time") or 0) or await asyncio.to_thread(get_audio_duration, str(final_path))
        return {"title": Path(orig_name).stem, "file": str(final_path), "duration": dur, "source": "Rubika"}

    rtext = (rmsg.get("text") or "").strip()
    if rtext:
        url = extract_first_url(rtext)
        if url and is_spotify_url(url):
            await reply("🎧 در حال دانلود مستقیم از اسپاتیفای ...")
            track = await run_download_with_timeout(download_spotify_audio, url)
            return {"title": track.get("title") or "Spotify", "file": track.get("file"), "duration": track.get("duration") or 0, "source": "Spotify"}
        if url and is_youtube_url(url):
            await reply("🎬 در حال دانلود مستقیم از یوتیوب ...")
            track = await run_download_with_timeout(download_audio, url)
            return {"title": track.get("title") or "YouTube", "file": track.get("file"), "duration": track.get("duration") or 0, "source": track.get("source") or "YouTube"}
        await reply(f"⏳ در حال جست‌وجو و دانلود: «{rtext}»")
        track = await run_download_with_timeout(download_audio, rtext)
        return {"title": track.get("title") or rtext, "file": track.get("file"), "duration": track.get("duration") or 0, "source": track.get("source") or "Music"}

    raise RuntimeError("پیام ریپلای‌شده شامل فایل صوتی، لینک یا نام آهنگ نیست.")


def _pick_next_game_song(p):
    used = set(p.game.get("used") or [])
    pool = [s for s in GAME_SONGS if s["answer"] not in used] or list(GAME_SONGS)
    picked = random.choice(pool)
    used.add(picked["answer"])
    p.game["used"] = list(used)
    p.game["answer"] = picked["answer"]
    p.game["hint"] = picked["hint"]
    return picked


# ==================== پردازش دستورات ربات ====================
async def handle_command(reply, text, user_guid, replied_msg=None, chat_guid=None, client=None):
    t = fa_to_en_digits(text.strip())
    start_ts = time.time()
    p = get_player(chat_guid)

    # ---------- اشتراک و شارژ گروه ----------
    if t.startswith("شارژ "):
        if not is_creator(user_guid):
            return await reply("⛔️ این دستور فقط برای سازنده ربات مجاز است.")
        parts = t.split()
        if len(parts) < 2 or not parts[1].isdigit() or int(parts[1]) <= 0:
            return await reply("⚠️ فرمت صحیح:\nشارژ 30")
        days = int(parts[1])
        db.charge_group(chat_guid, days)
        rem_days = int(db.get_group_charge_remaining(chat_guid) // 86400)
        return await reply(f"✓ اشتراک گروه به مدت {days} روز تمدید شد.\n⏳ اعتبار باقی‌مانده: {rem_days} روز")

    if t == "لغو شارژ":
        if not is_creator(user_guid):
            return await reply("⛔️ این دستور فقط برای سازنده ربات مجاز است.")
        if db.remove_group_charge(chat_guid):
            return await reply("✓ اشتراک این گروه با موفقیت لغو شد.")
        return await reply("ℹ️ این گروه اشتراک فعالی ندارد.")

    if t in ("وضعیت اشتراک", "اعتبار گروه", "اشتراک"):
        return await reply(build_subscription_text(chat_guid))

    if chat_guid and not db.is_group_charged(chat_guid) and not is_creator(user_guid):
        return

    if not db.data.get("active", True) and not (is_owner(user_guid) and t in ("فعال", "روشن", "تغییر وضعیت")):
        return

    # ---------- اطلاعات عمومی ----------
    if t == "راهنما":
        return await reply(HELP_TEXT)

    if t == "پینگ":
        ms = max(1, int((time.time() - start_ts) * 1000))
        return await reply(f"🏓 پینگ سرور: {ms}ms")

    if t == "تست وبسرویس" or t.startswith("تست سرچ"):
        if not db.is_admin(user_guid):
            return await reply("⛔️ این دستور فقط برای مالک و ادمین مجاز است.")
        test_q = t.replace("تست وبسرویس", "").replace("تست سرچ", "").strip() or "محسن چاوشی"
        await reply(f"🧪 در حال تست اتصال به apis.parssource.ir/smusic برای «{test_q}» ...")
        res = await asyncio.to_thread(test_parssource_api, test_q)
        if not res.get("ok"):
            return await reply(f"✕ خطا در اتصال به وب‌سرویس ({res.get('ms', 0)}ms):\n{res.get('error')}")
        quals = "/".join(res.get("first_qualities") or []) or "نامشخص"
        return await reply(
            f"✅ وب‌سرویس Parssource smusic متصل است!\n{DIV}\n"
            f"◉ زمان پاسخ: {res['ms']}ms\n"
            f"◉ تعداد نتایج خوانده‌شده: {res['count']}\n"
            f"◉ کلیدهای JSON: {', '.join(res.get('raw_keys') or [])}\n"
            f"◉ نتیجه اول: {res.get('first_title') or 'ندارد'}\n"
            f"◉ سایت منبع: {res.get('first_site') or 'نامشخص'} | کیفیت: {quals}\n"
            f"◉ لینک مستقیم MP3: {'دارد ✓' if res.get('first_has_mp3') else 'ندارد ✕'}"
        )

    if t == "وضعیت":
        st = "🟢 روشن" if db.data.get("active", True) else "🔴 خاموش"
        cur = p.current["title"] if p.current else "پخشی فعال نیست"
        return await reply(
            f"📊 وضعیت ربات\n{DIV}\n"
            f"◉ حالت: {st}\n"
            f"◉ در حال پخش: {cur}\n"
            f"◉ صف انتظار: {len(p.queue)} آهنگ\n"
            f"◉ کیفیت خروجی: {p.quality}kbps"
        )

    if t == "مقام من":
        role = (
            "سازنده 🛠" if is_creator(user_guid)
            else "مالک 👑" if is_owner(user_guid)
            else "ادمین 🛡" if db.is_admin(user_guid)
            else "کاربر ویژه ⭐" if db.is_vip(user_guid)
            else "کاربر عادی 👤"
        )
        return await reply(f"🎖 مقام شما در ربات: {role}")

    if t == "سازنده":
        creator = os.getenv("CREATOR_NAME", "مهدی").strip()
        channel = os.getenv("CHANNEL_ID", "").strip()
        extra = f"\n📢 کانال رسمی: {channel}" if channel else ""
        return await reply(f"🛠 سازنده ربات: {creator}{extra}")

    # ---------- افزودن به صف ----------
    if t in ("افزودن به صف", "اضافه به صف") and replied_msg:
        await reply("⏳ در حال افزودن پیام ریپلای‌شده به صف ...")
        try:
            item = await _prepare_replied_track(client, chat_guid, replied_msg, reply)
            if not p.current:
                return await play_track_file(client, chat_guid, reply, item["file"], item["title"], item["duration"], source=item["source"])
            p.queue.append(item)
            return await reply(f"➕ به صف اضافه شد (#{len(p.queue)}):\n🎼 {item['title']}")
        except Exception as e:
            return await reply(f"✕ خطا در افزودن به صف: {e}")

    if RE_ADD_QUEUE.match(t):
        query = RE_ADD_QUEUE.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام آهنگ یا لینک را بعد از دستور بنویسید.")
        await reply(f"⏳ در حال دانلود برای صف: «{query}» ...")
        try:
            track = await run_download_with_timeout(download_audio, query)
            item = {
                "title": track.get("title") or query,
                "file": track.get("file"),
                "duration": track.get("duration") or 0,
                "source": track.get("source") or "Queue",
            }
            if not p.current:
                return await play_track_file(client, chat_guid, reply, item["file"], item["title"], item["duration"], source=item["source"])
            p.queue.append(item)
            return await reply(f"➕ به صف اضافه شد (#{len(p.queue)}):\n🎼 {item['title']}")
        except Exception as e:
            return await reply(f"✕ خطا در افزودن به صف: {e}")

    # ---------- رادیو آنلاین (لیست ۱۰۴ شبکه صداوسیما + خارجی + سفارشی + پخش زنده) ----------
    if t in ("لیست رادیو", "رادیوها", "رادیو ها", "ایستگاه های رادیو", "ایستگاه‌های رادیو", "رادیو ایرانی", "رادیو فارسی"):
        stations = get_irib_radio_catalog(custom_stations=db.get_custom_radios(), category="all")
        p.last_search[user_guid] = stations
        return await reply(_format_irib_list_lines(stations, header="◄ لیست رادیو 〔 📻 〕"))

    if t in ("لیست رادیو استانی", "رادیو استانی", "رادیوهای استانی"):
        stations = get_irib_radio_catalog(custom_stations=db.get_custom_radios(), category="provincial")
        p.last_search[user_guid] = stations
        return await reply(_format_irib_list_lines(stations, header="◄ لیست رادیوهای استانی 〔 📻 〕"))

    if t in ("لیست رادیو نما", "رادیو نما", "رادیونما", "لیست نما", "نماها"):
        stations = get_irib_radio_catalog(custom_stations=db.get_custom_radios(), category="nama")
        p.last_search[user_guid] = stations
        return await reply(_format_irib_list_lines(stations, header="◄ لیست رادیو نما 〔 📺 〕"))

    if t in ("لیست رادیو خارجی", "رادیو خارجی", "رادیوهای خارجی"):
        stations = get_builtin_radio_stations(custom_stations=db.get_custom_radios())
        p.last_search[user_guid] = stations
        return await reply(_format_radio_list_lines("🌍 ایستگاه‌های رادیو خارجی 24/7", stations))

    if t in ("رادیو بدون پروکسی", "رادیو فارسی آنلاین", "رادیو فارسی زنده", "رادیو آنلاین فارسی"):
        await reply("📻 در حال دریافت ایستگاه‌های فارسی زنده و بدون نیاز به پروکسی ...")
        stations = await asyncio.to_thread(get_persian_radio_stations, 15, db.get_custom_radios())
        if not stations:
            return await reply("✕ ایستگاه فارسی فعالی پیدا نشد؛ می‌توانید از «رادیو خارجی» یا «سرچ رادیو» استفاده کنید.")
        p.last_search[user_guid] = stations
        return await reply(_format_radio_list_lines("🇮🇷 ایستگاه‌های فارسی زنده (بدون نیاز به پروکسی)", stations))

    if t.startswith("تست رادیو"):
        if not db.is_admin(user_guid):
            return await reply("⛔️ این دستور فقط برای مالک و ادمین مجاز است.")
        q_rad = t[len("تست رادیو"):].strip() or "1"
        st = get_irib_station_by_id(int(q_rad), custom_stations=db.get_custom_radios()) if q_rad.isdigit() else None
        if not st:
            matches = match_irib_stations(q_rad, custom_stations=db.get_custom_radios(), max_results=1)
            st = matches[0] if matches else None
        if not st:
            return await reply("⚠️ ایستگاهی با این شماره یا نام در لیست ۱ تا ۱۰۴ پیدا نشد.")
        await reply(f"🧪 در حال تست اتصال بدون پروکسی برای «{st['title']}» ...")
        res = await asyncio.to_thread(test_irib_station_connectivity, st, db.get_custom_radios())
        lines = [
            f"📻 نتیجه تست «{st['title']}»",
            DIV,
            f"◉ تعداد لینک‌های بررسی‌شده: {len(res['details'])} از {res['total_candidates']}",
            f"◉ وضعیت اتصال: {'متصل بدون پروکسی ✅' if res['working_url'] else 'مسدود/ناموفق روی IP فعلی ✕'}",
            DIV,
        ]
        lines.extend(res["details"] or ["هیچ لینک کاندیدایی پیدا نشد."])
        return await reply("\n".join(lines))

    if RE_ADD_RADIO.match(t):
        if not db.is_admin(user_guid):
            return await reply("⛔️ افزودن ایستگاه رادیویی فقط برای مالک و ادمین مجاز است.")
        payload = RE_ADD_RADIO.sub("", t).strip()
        if "|" in payload:
            r_name, r_url = [x.strip() for x in payload.split("|", 1)]
            r_url = re.sub(r"^https?://", lambda x: x.group(0).lower(), r_url, flags=re.I)
        else:
            r_url = extract_first_url(payload) or ""
            r_name = re.sub(re.escape(r_url), "", payload, flags=re.I).strip(" -|:") if r_url else ""
        if not r_name or not r_url or not r_url.startswith(("http://", "https://")):
            return await reply("⚠️ فرمت صحیح:\nافزودن رادیو نام ایستگاه | https://stream-url")
        db.add_custom_radio(r_name, r_url)
        return await reply(f"✓ ایستگاه رادیویی «{r_name}» ذخیره شد.\n📻 برای پخش بنویسید: پخش رادیو {r_name}")

    if RE_DEL_RADIO.match(t):
        if not db.is_admin(user_guid):
            return await reply("⛔️ حذف ایستگاه رادیویی فقط برای مالک و ادمین مجاز است.")
        target = RE_DEL_RADIO.sub("", t).strip()
        if not target:
            return await reply("⚠️ نام یا شماره ایستگاه را بنویسید. نمونه: حذف رادیو 1")
        removed = db.remove_custom_radio(target)
        if removed:
            return await reply(f"🗑 ایستگاه رادیویی «{removed}» حذف شد.")
        return await reply("ℹ️ ایستگاه سفارشی با این نام یا شماره پیدا نشد.")

    if RE_SEARCH_RADIO.match(t):
        query = RE_SEARCH_RADIO.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام ایستگاه یا ژانر را بعد از «سرچ رادیو» بنویسید. نمونه: سرچ رادیو جوان یا سرچ رادیو لوفای")
        await reply(f"📻 در حال جست‌وجوی ایستگاه رادیویی برای «{query}» ...")
        stations = await asyncio.to_thread(search_radio_stations, query, 10, db.get_custom_radios())
        if not stations:
            return await reply(f"✕ ایستگاه رادیویی برای «{query}» پیدا نشد.")
        p.last_search[user_guid] = stations
        return await reply(_format_radio_list_lines(f"📻 نتایج رادیو برای «{query}»", stations))

    if t in ("پخش رادیو", "رادیو") and replied_msg:
        rmsg = await fetch_replied_message(client, chat_guid, replied_msg)
        rtext = ((rmsg or {}).get("text") or "").strip()
        url = extract_first_url(rtext)
        if not url:
            return await reply("⚠️ پیام ریپلای‌شده لینک معتبر استریم رادیو ندارد.")
        await reply("📻 در حال اتصال به استریم زنده رادیو ...")
        await play_radio_stream(client, chat_guid, reply, url, title="رادیو زنده")
        return

    if RE_PLAY_RADIO.match(t):
        query = RE_PLAY_RADIO.sub("", t).strip()
        if not query:
            stations = get_irib_radio_catalog(custom_stations=db.get_custom_radios(), category="all")
            p.last_search[user_guid] = stations
            return await reply(_format_irib_list_lines(stations, header="◄ لیست رادیو 〔 📻 〕"))
        url = extract_first_url(query)
        if url:
            custom_title = query.replace(url, "").strip(" -|:") or "رادیو زنده"
            await reply(f"📻 در حال اتصال به استریم زنده:\n🎙 {custom_title}")
            await play_radio_stream(client, chat_guid, reply, url, title=custom_title)
            return
        if query.isdigit():
            st = get_irib_station_by_id(int(query), custom_stations=db.get_custom_radios())
            if st:
                await reply(f"📻 در حال اتصال به ایستگاه {en_to_fa_digits(st['id'])}:\n🎙 {st['title']}")
                if st.get("is_irib"):
                    await play_irib_station(client, chat_guid, reply, st)
                else:
                    await play_radio_stream(
                        client, chat_guid, reply, st["url"],
                        title=st["title"], genre=st.get("genre") or "",
                        country=st.get("country") or "", bitrate=st.get("bitrate") or 0,
                    )
                return
            return await reply("⚠️ شماره ایستگاه معتبر نیست؛ عدد بین ۱ تا ۱۰۴ وارد کنید یا «لیست رادیو» را ببینید.")
        # ابتدا تطبیق فوری با ۱۰۴ شبکه صداوسیما (بدون معطلی برای جست‌وجوی خارجی)
        irib_matches = match_irib_stations(query, custom_stations=db.get_custom_radios(), max_results=3)
        if irib_matches:
            p.last_search[user_guid] = irib_matches
            chosen = irib_matches[0]
            await reply(f"📻 در حال اتصال به {chosen['title']} ...")
            if chosen.get("is_irib"):
                await play_irib_station(client, chat_guid, reply, chosen)
            else:
                await play_radio_stream(client, chat_guid, reply, chosen["url"], title=chosen["title"], genre=chosen.get("genre") or "")
            return
        await reply(f"📻 در حال جست‌وجو و اتصال به رادیو «{query}» ...")
        try:
            stations = await asyncio.wait_for(
                asyncio.to_thread(search_radio_stations, query, 8, db.get_custom_radios()),
                timeout=16,
            )
        except Exception as err:
            return await reply(f"✕ خطا در جست‌وجوی رادیو: {err}")
        if not stations:
            return await reply(f"✕ ایستگاه رادیویی برای «{query}» پیدا نشد.")
        p.last_search[user_guid] = stations
        candidates = stations[:6]
        for idx_c, st in enumerate(candidates):
            is_last = idx_c == len(candidates) - 1
            if st.get("is_irib"):
                ok = await play_irib_station(client, chat_guid, reply, st, silent_errors=(not is_last))
            else:
                ok = await play_radio_stream(
                    client, chat_guid, reply, st["url"],
                    title=st["title"], genre=st.get("genre") or "",
                    country=st.get("country") or "", bitrate=st.get("bitrate") or 0,
                    silent_errors=(not is_last),
                )
            if ok:
                return
        return

    # ---------- جست‌وجو ----------
    if RE_SEARCH_CATALOG.match(t):
        is_deezer = t.startswith(("سرچ دیزر ", "دیزر "))
        query = RE_SEARCH_CATALOG.sub("", t).strip()
        search_fn, src_label = (search_deezer_music, "Deezer") if is_deezer else (search_itunes_music, "iTunes")
        if not query:
            return await reply("⚠️ نام آهنگ را بعد از دستور بنویسید.")
        results = await asyncio.to_thread(search_fn, query, 5)
        if not results:
            return await reply(f"✕ نتیجه‌ای در {src_label} برای «{query}» پیدا نشد.")

        p.last_search[user_guid] = results
        first = results[0]
        lines = [f"🔎 نتایج {src_label} برای «{query}»", DIV]
        lines.extend([f"{r['id']}. {r['title']}" for r in results])
        lines.append(f"{DIV}\n⏳ در حال دانلود نتیجه ۱: {first['title']}")
        await reply("\n".join(lines))
        try:
            track = await run_download_with_timeout(download_audio, first.get("title") or query)
            await play_track_file(client, chat_guid, reply, track.get("file"), first.get("title") or track.get("title") or query, track.get("duration") or first.get("duration") or 0, source=src_label)
        except Exception as e:
            await reply(f"✕ خطا در دانلود ({src_label}): {e}")
        return

    if RE_SEARCH_GOOGLE.match(t):
        query = RE_SEARCH_GOOGLE.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام آهنگ را بعد از «سرچ گوگل» بنویسید.")
        await reply(f"🌐 در حال جست‌وجو در گوگل برای «{query}» ...")
        try:
            results = await asyncio.to_thread(search_google_web_music, query, 5)
            if not results:
                return await reply(f"✕ نتیجه‌ای در گوگل برای «{query}» پیدا نشد.")
            p.last_search[user_guid] = results
            lines = [f"🌐 نتایج گوگل برای «{query}»", DIV]
            for r in results:
                dom = urllib.parse.urlparse(r.get("url") or "").netloc.replace("www.", "")
                tag = f" ({dom})" if dom else ""
                lines.append(f"{r['id']}. {r['title']}{tag}")
            lines.append(f"{DIV}\n💡 برای دانلود و پخش، شماره نتیجه را ارسال کنید.")
            await reply("\n".join(lines))
        except Exception as e:
            await reply(f"✕ خطا در سرچ گوگل: {e}")
        return

    if t.startswith("سرچ یوتیوب "):
        query = t[len("سرچ یوتیوب "):].strip()
        if not query:
            return await reply("⚠️ نام آهنگ را بعد از «سرچ یوتیوب» بنویسید.")
        await reply(f"🎬 در حال جست‌وجو در یوتیوب برای «{query}» ...")
        results = await asyncio.to_thread(search_youtube_music, query, 5)
        if not results:
            return await reply(f"✕ نتیجه‌ای در یوتیوب برای «{query}» پیدا نشد.")
        p.last_search[user_guid] = results
        lines = [f"🎬 نتایج یوتیوب برای «{query}»", DIV]
        for r in results:
            dur = format_time(r.get("duration") or 0) if r.get("duration") else "--:--"
            lines.append(f"{r['id']}. {r['title']} ({dur})")
        lines.append(f"{DIV}\n💡 برای دانلود و پخش، شماره نتیجه را ارسال کنید.")
        return await reply("\n".join(lines))

    if t in ("صفحه بعد", "صفحه بعدی", "صفحه قبل", "صفحه قبلی") and user_guid in p.last_search_meta:
        meta = p.last_search_meta[user_guid]
        is_next = t in ("صفحه بعد", "صفحه بعدی")
        new_page = (meta["page"] + 1) if is_next else max(1, meta["page"] - 1)
        if not is_next and meta["page"] <= 1:
            return await reply("ℹ️ هم‌اکنون در صفحه ۱ هستید.")
        q = meta["query"]
        is_8d_mode = meta["mode"] == "8d"
        try:
            if is_8d_mode:
                results = await asyncio.to_thread(search_8d_music, q, 8, new_page)
                header = f"🎧 نتایج 8D برای «{q}»"
            else:
                results = await asyncio.to_thread(search_parssource_music, q, 10, new_page)
                header = f"🔎 نتایج جست‌وجو برای «{q}»"
            if not results:
                return await reply(f"ℹ️ نتیجه بیشتری در صفحه {new_page} برای «{q}» وجود ندارد.")
            p.last_search[user_guid] = results
            p.last_search_meta[user_guid] = {"mode": meta["mode"], "query": q, "page": new_page}
            return await reply(_format_music_search_lines(header, results, page=new_page, is_8d=is_8d_mode))
        except Exception as e:
            return await reply(f"✕ خطا در دریافت صفحه {new_page}: {e}")

    if RE_SEARCH_8D.match(t):
        raw_q = RE_SEARCH_8D.sub("", t).strip()
        query, page = _extract_query_and_page(raw_q)
        if not query:
            return await reply("⚠️ نام آهنگ را بعد از «سرچ هشت بعدی» یا «سرچ 8D» بنویسید.")
        await reply(f"🎧 در حال جست‌وجوی هشت‌بعدی برای «{query}» ...")
        try:
            results = await asyncio.to_thread(search_8d_music, query, 8, page)
            if not results:
                return await reply(f"✕ نتیجه‌ای برای «{query}» پیدا نشد.")
            p.last_search[user_guid] = results
            p.last_search_meta[user_guid] = {"mode": "8d", "query": query, "page": page}
            await reply(_format_music_search_lines(f"🎧 نتایج هشت‌بعدی (8D) برای «{query}»", results, page=page, is_8d=True))
        except Exception as e:
            await reply(f"✕ خطا در سرچ 8D: {e}")
        return

    if RE_SEARCH_GENERAL.match(t):
        raw_q = RE_SEARCH_GENERAL.sub("", t).strip()
        query, page = _extract_query_and_page(raw_q)
        if not query:
            return await reply("⚠️ نام آهنگ یا خواننده را بعد از «سرچ آهنگ» بنویسید.")
        await reply(f"🔎 در حال جست‌وجوی «{query}» ...")
        results = []
        try:
            results = await asyncio.to_thread(search_parssource_music, query, 10, page)
        except Exception:
            pass
        if not results and page == 1 and not PARSSOURCE_ONLY:
            try:
                results = await asyncio.to_thread(search_gfw_music, query, 8)
            except Exception:
                pass
        if not results and page == 1 and not PARSSOURCE_ONLY:
            results = await asyncio.to_thread(google_search_music, query, 8)
        if not results:
            return await reply(f"✕ آهنگی با نام «{query}» پیدا نشد.")
        p.last_search[user_guid] = results
        p.last_search_meta[user_guid] = {"mode": "general", "query": query, "page": page}
        return await reply(_format_music_search_lines(f"🔎 نتایج جست‌وجو برای «{query}»", results, page=page, is_8d=False))

    # ---------- انتخاب شماره نتیجه ----------
    if t.isdigit() and user_guid in p.last_search:
        num_val = int(t)
        results = p.last_search[user_guid]
        item = next((r for r in results if r.get("id") == num_val), None)
        if item is None and 1 <= num_val <= len(results):
            item = results[num_val - 1]
        if item is not None:
            if item.get("is_radio"):
                await reply(f"📻 در حال اتصال به رادیو زنده:\n🎙 {item['title']}")
            else:
                await reply(f"⏳ در حال دانلود و پخش:\n🎼 {item['title']}")
            try:
                src_name = item.get("source") or "YouTube"
                item_url = item.get("url") or ""
                if item.get("is_radio"):
                    if item.get("is_irib"):
                        await play_irib_station(client, chat_guid, reply, item)
                    elif item_url:
                        await play_radio_stream(
                            client, chat_guid, reply, item_url,
                            title=item.get("title") or "رادیو زنده",
                            genre=item.get("genre") or "",
                            country=item.get("country") or "",
                            bitrate=item.get("bitrate") or 0,
                        )
                    return
                is_8d_item = bool(item.get("is_8d"))
                if is_8d_item:
                    term = (item_url or item.get("title")) if (src_name in ("Parssource smusic", "YouTube") or ".mp3" in item_url.lower()) else (item.get("title") or item_url)
                    track = await run_download_with_timeout(
                        download_8d_audio,
                        term,
                        None,
                        item.get("title") or "",
                        item.get("alt_urls") or [],
                        item.get("page_url") or "",
                    )
                    display_title = item.get("title") or track.get("title") or term
                    if "(8d)" not in display_title.lower():
                        display_title = f"{display_title} (8D)"
                    play_source = "8D Audio"
                elif src_name == "Parssource smusic":
                    track = None
                    last_ps_err = None
                    try:
                        track = await run_download_with_timeout(download_parssource_item, item)
                    except Exception as ps_err:
                        last_ps_err = ps_err
                        print(f"[Parssource Select Primary Failed] {item.get('title')}: {ps_err}", flush=True)
                        # تلاش خودکار روی سایر سایت‌های منبعِ همین آهنگ در نتایج Parssource
                        wanted_norm = _norm_answer(item.get("track_title") or item.get("title") or "")
                        for alt_item in results:
                            if alt_item is item or alt_item.get("source") != "Parssource smusic":
                                continue
                            alt_norm = _norm_answer(alt_item.get("track_title") or alt_item.get("title") or "")
                            if wanted_norm and alt_norm and (wanted_norm in alt_norm or alt_norm in wanted_norm):
                                try:
                                    track = await run_download_with_timeout(download_parssource_item, alt_item, timeout=18)
                                    break
                                except Exception as alt_err:
                                    last_ps_err = alt_err
                    if track is None:
                        if PARSSOURCE_ONLY:
                            raise RuntimeError(f"دانلود از سرور سایت منبع Parssource ناموفق بود: {last_ps_err}")
                        track = await run_download_with_timeout(
                            lambda: download_audio(item.get("title") or item_url, skip_parssource=True)
                        )
                    display_title = item.get("title") or track.get("title") or "Music"
                    play_source = track.get("source") or "Parssource smusic"
                elif src_name.lower().startswith("google"):
                    track = await run_download_with_timeout(download_from_google_result, item_url, item.get("title") or "", item.get("query") or "")
                    display_title = track.get("title") or item.get("title") or item.get("query") or "Google"
                    play_source = track.get("source") or "Google"
                elif src_name == "YouTube" and item_url:
                    track = await run_download_with_timeout(download_audio, item_url, None, item.get("title"))
                    display_title = item.get("title") or track.get("title") or item_url
                    play_source = track.get("source") or "YouTube"
                elif item_url and ".mp3" in item_url.lower():
                    track = await run_download_with_timeout(download_audio, item_url, None, item.get("title"))
                    display_title = item.get("title") or track.get("title") or item_url
                    play_source = track.get("source") or src_name
                else:
                    term = item.get("title") or item_url
                    track = await run_download_with_timeout(download_audio, term)
                    display_title = item.get("title") or track.get("title") or term
                    play_source = track.get("source") or src_name
                await play_track_file(client, chat_guid, reply, track.get("file"), display_title, track.get("duration") or item.get("duration") or 0, source=play_source)
            except Exception as e:
                await reply(f"✕ خطا در دانلود و پخش: {e}")
        return

    # ---------- تنظیم ارسال فایل آهنگ ----------
    if t == "فایل آهنگ خاموش":
        db.set_send_audio_enabled(chat_guid, False)
        return await reply("🔇 ارسال فایل MP3 در این گروه غیرفعال شد.")
    if t == "فایل آهنگ روشن":
        db.set_send_audio_enabled(chat_guid, True)
        return await reply("🔊 ارسال فایل MP3 در این گروه فعال شد.")

    # ---------- پخش با ریپلای ----------
    if t == "پخش" and replied_msg:
        await reply("⏳ در حال بررسی پیام ریپلای‌شده ...")
        try:
            item = await _prepare_replied_track(client, chat_guid, replied_msg, reply)
            return await play_track_file(client, chat_guid, reply, item["file"], item["title"], item["duration"], source=item["source"])
        except Exception as e:
            return await reply(f"✕ خطا در پخش ریپلای: {e}")

    # ---------- پخش مستقیم اسپاتیفای ----------
    if RE_PLAY_SPOTIFY.match(t):
        query = RE_PLAY_SPOTIFY.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام آهنگ یا لینک اسپاتیفای را بعد از دستور بنویسید.")
        await reply(f"🎧 در حال دانلود مستقیم از اسپاتیفای:\n🎼 {query}")
        try:
            track = await run_download_with_timeout(download_spotify_audio, query)
            await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or query, track.get("duration") or 0, source="Spotify")
        except Exception as e:
            await reply(f"✕ خطا در دانلود از اسپاتیفای: {e}")
        return

    # ---------- پخش مستقیم یوتیوب ----------
    if RE_PLAY_YT.match(t):
        query = RE_PLAY_YT.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام آهنگ یا لینک یوتیوب را بعد از دستور بنویسید.")
        url = extract_first_url(query)
        if url and is_youtube_url(url):
            yt_url, yt_title, yt_dur, fb_query = url, "YouTube", 0, None
            await reply("🎬 در حال دانلود مستقیم از لینک یوتیوب ...")
        else:
            await reply(f"🎬 در حال جست‌وجو در یوتیوب برای «{query}» ...")
            results = await asyncio.to_thread(search_youtube_music, query, 1)
            if not results:
                yt_url, yt_title, yt_dur, fb_query = query, query, 0, query
                await reply(f"ℹ️ مورد مستقیمی در یوتیوب یافت نشد؛ دانلود از منبع جایگزین برای «{query}» ...")
            else:
                first = results[0]
                yt_url, yt_title, yt_dur, fb_query = first.get("url"), first.get("title") or query, first.get("duration") or 0, query
                await reply(f"✦ پیدا شد: {yt_title}\n⏳ در حال دانلود و پخش ...")
        try:
            track = await run_download_with_timeout(download_audio, yt_url, None, fb_query)
            await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or yt_title, track.get("duration") or yt_dur, source=track.get("source") or "YouTube")
        except Exception as e:
            await reply(f"✕ خطا در دانلود از یوتیوب: {e}")
        return

    # ---------- پخش مستقیم گوگل ----------
    if RE_PLAY_GOOGLE.match(t):
        query = RE_PLAY_GOOGLE.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام آهنگ یا لینک را بعد از «پخش گوگل» بنویسید.")
        url = extract_first_url(query)
        try:
            if url:
                await reply("🌐 در حال بررسی و استخراج مستقیم فایل صوتی ...")
                track = await run_download_with_timeout(download_from_google_result, url, "", query)
                title = track.get("title") or query
            else:
                await reply(f"🌐 در حال جست‌وجوی مستقیم در گوگل برای «{query}» ...")
                results = await asyncio.to_thread(search_google_web_music, query, 5)
                if not results:
                    return await reply(f"✕ نتیجه‌ای در گوگل برای «{query}» پیدا نشد.")
                p.last_search[user_guid] = results
                first = results[0]
                dom = urllib.parse.urlparse(first.get("url") or "").netloc.replace("www.", "")
                tag = f" ({dom})" if dom else ""
                await reply(f"✦ پیدا شد: {first['title']}{tag}\n⏳ در حال استخراج و دانلود مستقیم MP3 ...")
                track = await run_download_with_timeout(download_first_from_google_results, results, query)
                title = track.get("title") or first.get("title") or query
            await play_track_file(client, chat_guid, reply, track.get("file"), title, track.get("duration") or 0, source=track.get("source") or "Google")
        except Exception as e:
            await reply(f"✕ خطا در پخش گوگل: {e}")
        return

    # ---------- پخش مستقیم 8D ----------
    if RE_PLAY_8D.match(t):
        query = RE_PLAY_8D.sub("", t).strip()
        if not query:
            return await reply("⚠️ نام آهنگ را بعد از «پخش 8D» بنویسید.")
        await reply(f"🎧 در حال آماده‌سازی نسخه 8D برای «{query}» ...")
        try:
            track = await run_download_with_timeout(download_8d_audio, query)
            await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or f"{query} (8D)", track.get("duration") or 0, source="8D Audio")
        except Exception as e:
            await reply(f"✕ خطا در پخش 8D: {e}")
        return

    # ---------- پخش لیست شخصی ----------
    if t in ("پخش لیست 1", "پخش لیست 2", "پخش لیست 3"):
        slot = t.split()[-1]
        user_pl = db.data["playlists"].get(user_guid, {"1": [], "2": [], "3": []})
        msg_ids = user_pl.get(slot) or []
        if not msg_ids:
            return await reply(f"ℹ️ لیست {slot} شما خالی است.")
        await reply(f"📂 در حال آماده‌سازی لیست {slot} ({len(msg_ids)} مورد) ...")
        loaded = 0
        for saved_mid in msg_ids[:15]:
            try:
                item = await _prepare_replied_track(client, chat_guid, saved_mid, reply)
                if loaded == 0:
                    await play_track_file(client, chat_guid, reply, item["file"], item["title"], item["duration"], source=f"Playlist {slot}")
                else:
                    p.queue.append(item)
                loaded += 1
            except Exception:
                continue
        if loaded == 0:
            return await reply(f"✕ هیچ‌یک از آهنگ‌های لیست {slot} قابل دریافت نبود.")
        if loaded > 1:
            return await reply(f"✓ {loaded} آهنگ از لیست {slot} آماده شد (۱ در حال پخش، {loaded - 1} در صف).")
        return

    if t == "پخش تصادفی":
        p.shuffle = not p.shuffle
        if p.shuffle:
            random.shuffle(p.queue)
        return await reply(f"🔀 پخش تصادفی: {'روشن ✅' if p.shuffle else 'خاموش ❌'}")

    # ---------- پخش عمومی (اولویت اول: Parssource smusic) ----------
    if t.startswith("پخش "):
        query = re.sub(r"^(?:آهنگ|اهنگ|موزیک|موسیقی)\s+", "", t[4:].strip(), flags=re.I).strip()
        if not query:
            return await reply("⚠️ نام آهنگ یا لینک را بعد از «پخش» بنویسید.")
        try:
            url = extract_first_url(query)
            if url and is_spotify_url(url):
                await reply("🎧 در حال دانلود مستقیم از اسپاتیفای ...")
                track = await run_download_with_timeout(download_spotify_audio, url)
                await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or "Spotify", track.get("duration") or 0, source="Spotify")
            elif url and is_youtube_url(url):
                await reply("🎬 در حال دانلود مستقیم از یوتیوب ...")
                track = await run_download_with_timeout(download_audio, url)
                await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or "YouTube", track.get("duration") or 0, source=track.get("source") or "YouTube")
            else:
                await reply(f"⏳ در حال جست‌وجو و دانلود: «{query}»")
                track = await run_download_with_timeout(download_audio, query)
                await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or query, track.get("duration") or 0, source=track.get("source") or "Music")
        except Exception as e:
            await reply(f"✕ خطا در دانلود و پخش: {e}")
        return

    if t == "موزیک رندوم":
        q = random.choice(["محسن چاوشی", "شادمهر عقیلی", "حامیم", "آرون افشار", "موزیک پاپ جدید ایرانی"])
        await reply(f"🎲 انتخاب تصادفی: «{q}»\n⏳ در حال دانلود و پخش ...")
        try:
            track = await run_download_with_timeout(download_audio, q)
            await play_track_file(client, chat_guid, reply, track.get("file"), track.get("title") or q, track.get("duration") or 0, source=track.get("source") or "Random")
        except Exception as e:
            await reply(f"✕ خطا در پخش تصادفی: {e}")
        return

    # ---------- کنترل پخش ----------
    if t == "مکث":
        if not p.current:
            return await reply("ℹ️ در حال حاضر آهنگی پخش نمی‌شود.")
        state = ACTIVE_TASKS.get(chat_guid)
        if state and not p.paused:
            state["accumulated"] = get_current_elapsed(chat_guid)
            state["last_tick"] = time.monotonic()
        p.paused = True
        await _try_vc_method(p.vc_conn, ("pause", "mute"))
        return await reply("⏸ پخش به حالت مکث درآمد.")
    if t == "ادامه":
        if not p.current:
            return await reply("ℹ️ در حال حاضر آهنگی برای ادامه وجود ندارد.")
        state = ACTIVE_TASKS.get(chat_guid)
        if state:
            state["last_tick"] = time.monotonic()
        p.paused = False
        await _try_vc_method(p.vc_conn, ("resume", "unmute", "play"))
        return await reply("▶️ پخش ادامه یافت.")
    if t in ("توقف", "اتمام", "استپ", "قطع", "/stop"):
        stopped = await stop_playback(chat_guid, record_history=True)
        return await reply("⏹ پخش متوقف شد." if stopped else "ℹ️ در حال حاضر آهنگی پخش نمی‌شود.")
    if t == "بعدی":
        if not p.queue:
            return await reply("ℹ️ صف پخش خالی است.")
        idx = random.randrange(len(p.queue)) if p.shuffle else 0
        nxt = p.queue.pop(idx)
        if nxt.get("file") and os.path.exists(nxt["file"]):
            return await play_track_file(client, chat_guid, reply, nxt["file"], nxt.get("title") or "بعدی", nxt.get("duration") or 0, source=nxt.get("source") or "Queue")
        p.current = nxt
        return await reply(f"⏭ آهنگ بعدی: {nxt['title']}")
    if t == "قبلی":
        if not p.history:
            return await reply("ℹ️ تاریخچه پخش خالی است.")
        prev_t = p.history.pop()
        if prev_t.get("file") and os.path.exists(prev_t["file"]):
            return await play_track_file(client, chat_guid, reply, prev_t["file"], prev_t.get("title") or "قبلی", prev_t.get("duration") or 0, source=prev_t.get("source") or "History", record_history=False)
        p.current = prev_t
        return await reply(f"⏮ برگشت به: {prev_t['title']}")
    if t == "از اول":
        if p.current and p.current.get("is_radio"):
            return await reply("📻 پخش زنده رادیو قابلیت برگشت به ابتدا ندارد.")
        if p.current and chat_guid in ACTIVE_TASKS:
            await reply("🔄 در حال پخش مجدد از ابتدا ...")
            await restart_with_effects(client, chat_guid, reply, explicit_seek=0)
            return
        p.position = 0.0
        return await reply("🔄 موقعیت پخش به ابتدا بازگشت.")
    if t.startswith(("جلو ", "عقب ")):
        if p.current and p.current.get("is_radio"):
            return await reply("📻 در پخش زنده رادیو امکان جلو یا عقب بردن زمان وجود ندارد.")
        nums = RE_DIGITS.findall(t)
        sec = int(nums[0]) if nums else 10
        cur_pos = int(get_current_elapsed(chat_guid))
        dur = int((p.current or {}).get("duration") or 0)
        new_pos = (cur_pos + sec) if t.startswith("جلو ") else max(0, cur_pos - sec)
        if dur > 1:
            new_pos = min(new_pos, dur - 1)
        if p.current and chat_guid in ACTIVE_TASKS:
            await reply(f"{'⏩' if t.startswith('جلو ') else '⏪'} جابه‌جایی به {format_time(new_pos)} ...")
            await restart_with_effects(client, chat_guid, reply, explicit_seek=new_pos)
            return
        p.position = float(new_pos)
        return await reply(f"✓ زمان پخش روی {format_time(new_pos)} تنظیم شد.")
    if t == "صف پخش":
        if not p.queue:
            return await reply("ℹ️ صف پخش خالی است.")
        items = "\n".join(f"{i + 1}. {x['title']}" for i, x in enumerate(p.queue))
        return await reply(f"📜 صف پخش ({len(p.queue)})\n{DIV}\n{items}")
    if t == "تاریخچه پخش":
        if not p.history:
            return await reply("ℹ️ تاریخچه پخش خالی است.")
        items = "\n".join(f"{i + 1}. {x['title']}" for i, x in enumerate(p.history[-10:]))
        return await reply(f"🕒 تاریخچه پخش\n{DIV}\n{items}")
    if t.startswith("حذف از صف "):
        nums = RE_DIGITS.findall(t)
        if nums and 0 <= int(nums[0]) - 1 < len(p.queue):
            rem = p.queue.pop(int(nums[0]) - 1)
            return await reply(f"🗑 از صف حذف شد: {rem['title']}")
        return await reply("⚠️ شماره واردشده در صف معتبر نیست.")
    if t == "پاک کردن صف":
        p.queue.clear()
        return await reply("🧹 صف پخش پاک‌سازی شد.")
    if t == "تکرار آهنگ":
        p.repeat = "track"
        return await reply("🔂 تکرار تک‌آهنگ فعال شد.")
    if t == "تکرار لیست":
        p.repeat = "list"
        return await reply("🔁 تکرار لیست فعال شد.")
    if t == "لغو تکرار":
        p.repeat = "off"
        return await reply("✓ حالت تکرار خاموش شد.")

    # ---------- اکولایزر و تنظیمات صدا ----------
    if t.startswith("ولوم "):
        nums = RE_DIGITS.findall(t)
        if nums:
            p.volume = max(1, min(200, int(nums[0])))
            if p.current and chat_guid in ACTIVE_TASKS:
                await reply(f"🔊 اعمال ولوم {p.volume}% ...")
                await restart_with_effects(client, chat_guid, reply)
                return
            return await reply(f"🔊 ولوم روی {p.volume}% تنظیم شد.")
    if t.startswith("سرعت "):
        if p.current and p.current.get("is_radio"):
            return await reply("📻 تغییر سرعت روی پخش زنده رادیو پشتیبانی نمی‌شود (ولوم، بیس و تریبل فعال‌اند).")
        nums = RE_FLOAT.findall(t)
        if nums:
            p.speed = round(max(0.5, min(5.0, float(nums[0]))), 2)
            if p.current and chat_guid in ACTIVE_TASKS:
                await reply(f"⏩ اعمال سرعت {p.speed}x ...")
                await restart_with_effects(client, chat_guid, reply)
                return
            return await reply(f"⏩ سرعت پخش روی {p.speed}x تنظیم شد.")
    if t.startswith("بیس "):
        nums = RE_DIGITS.findall(t)
        if nums:
            p.bass = max(0, min(100, int(nums[0])))
            if p.current and chat_guid in ACTIVE_TASKS:
                await reply(f"🥁 اعمال بیس {p.bass}% ...")
                await restart_with_effects(client, chat_guid, reply)
                return
            return await reply(f"🥁 بیس روی {p.bass}% تنظیم شد.")
    if RE_TREBLE.match(t):
        nums = RE_DIGITS.findall(t)
        if not nums:
            return await reply(f"✨ تریبل فعلی: {p.treble}%\n💡 نمونه: تریبل 50 (بین 0 تا 100)")
        p.treble = max(0, min(100, int(nums[0])))
        if p.current and chat_guid in ACTIVE_TASKS:
            await reply(f"✨ اعمال تریبل {p.treble}% ...")
            await restart_with_effects(client, chat_guid, reply)
            return
        return await reply(f"✨ تریبل روی {p.treble}% تنظیم شد.")
    if t.startswith("کیفیت "):
        nums = RE_DIGITS.findall(t)
        if nums:
            q = int(nums[0])
            if q not in (128, 192, 256, 320):
                return await reply("⚠️ کیفیت مجاز فقط 128، 192، 256 یا 320 است.")
            p.quality = q
            if p.current and chat_guid in ACTIVE_TASKS:
                await reply(f"🎧 اعمال کیفیت {p.quality}kbps ...")
                await restart_with_effects(client, chat_guid, reply)
                return
            return await reply(f"🎧 کیفیت خروجی روی {p.quality}kbps تنظیم شد.")
    if t == "ریست صدا":
        p.volume, p.speed, p.bass, p.treble, p.quality = 100, 1.0, 0, 0, 320
        if p.current and chat_guid in ACTIVE_TASKS:
            await reply("♻️ تنظیمات اکولایزر ریست و اعمال شد.")
            await restart_with_effects(client, chat_guid, reply)
            return
        return await reply("♻️ تنظیمات اکولایزر به حالت استاندارد (320kbps) بازگشت.")

    # ---------- لیست شخصی ----------
    if t in ("لیست 1", "لیست 2", "لیست 3") and replied_msg:
        slot = t.split()[1]
        slot_list = db.data["playlists"].setdefault(user_guid, {"1": [], "2": [], "3": []})[slot]
        if str(replied_msg) not in slot_list:
            slot_list.append(str(replied_msg))
            db.save()
        return await reply(f"✓ با موفقیت به لیست {slot} اضافه شد. (تعداد: {len(slot_list)})")
    if t == "نمایش لیست":
        user_pl = db.data["playlists"].get(user_guid, {"1": [], "2": [], "3": []})
        msg = "\n".join(f"◉ لیست {k}: {len(v)} آهنگ" for k, v in user_pl.items())
        return await reply(f"📂 لیست‌های شخصی شما\n{DIV}\n{msg}\n{DIV}\n💡 برای پخش بنویسید: پخش لیست 1")
    if t.startswith("پاک لیست "):
        slot = t.split()[-1]
        if slot in ("1", "2", "3"):
            db.data["playlists"].setdefault(user_guid, {"1": [], "2": [], "3": []})[slot] = []
            db.save()
            return await reply(f"🗑 لیست {slot} پاک‌سازی شد.")

    # ---------- مسابقه حدس خواننده / آهنگ ----------
    if t.startswith("شروع مسابقه"):
        nums = RE_DIGITS.findall(t)
        rounds = max(1, min(10, int(nums[0]))) if nums else 5
        p.game = {
            "active": True,
            "rounds_left": rounds,
            "round_num": 1,
            "total_rounds": rounds,
            "answer": None,
            "hint": None,
            "used": [],
        }
        picked = _pick_next_game_song(p)
        return await reply(
            f"🏆 مسابقه حدس خواننده ({rounds} راند) آغاز شد!\n"
            f"✨ هر پاسخ صحیح: +۳ امتیاز\n"
            f"{DIV}\n"
            f"🎯 راند ۱ از {rounds}\n"
            f"💡 راهنمایی: {picked['hint']}"
        )
    if t == "راهنمایی" and p.game["active"]:
        ans = p.game.get("answer") or ""
        masked = f"تعداد حروف: {len(ans.replace(' ', ''))}" if ans else ""
        return await reply(f"💡 راهنمایی: {p.game['hint']}\n{masked}".strip())
    if t == "امتیاز مسابقه":
        scores = sorted(db.data["game_scores"].items(), key=lambda x: x[1], reverse=True)
        msg = "\n".join(f"{i + 1}. {k} — {v} امتیاز" for i, (k, v) in enumerate(scores[:10])) or "هنوز امتیازی ثبت نشده است."
        return await reply(f"🏅 جدول امتیازات\n{DIV}\n{msg}")
    if t == "پایان مسابقه":
        p.game["active"] = False
        return await reply("🏁 مسابقه به پایان رسید.")
    if p.game["active"] and p.game["answer"] and _norm_answer(p.game["answer"]) in _norm_answer(t):
        db.data["game_scores"][user_guid] = db.data["game_scores"].get(user_guid, 0) + 3
        db.save()
        solved_ans = p.game["answer"]
        p.game["rounds_left"] -= 1
        if p.game["rounds_left"] <= 0:
            p.game["active"] = False
            return await reply(f"🎉 پاسخ صحیح («{solved_ans}»)! +۳ امتیاز ثبت شد.\n🏁 تمام راندهای مسابقه به پایان رسید.")
        p.game["round_num"] += 1
        nxt_song = _pick_next_game_song(p)
        return await reply(
            f"🎉 پاسخ صحیح («{solved_ans}»)! +۳ امتیاز ثبت شد.\n"
            f"{DIV}\n"
            f"🎯 راند {p.game['round_num']} از {p.game['total_rounds']}\n"
            f"💡 راهنمایی: {nxt_song['hint']}"
        )

    # ---------- ویس‌چت ----------
    if t == "کال":
        try:
            res = await client.create_group_voice_chat(chat_guid)
            vc_id = extract_voice_chat_id(res)
            p.voice_chat_id = vc_id
            return await reply(f"🎤 ویس‌چت گروه ایجاد شد.\n🆔 شناسه: {vc_id}")
        except Exception as e:
            return await reply(f"✕ خطا در ایجاد ویس‌چت: {e}")

    if t in ("جوین", "جوین کال"):
        try:
            vc_id = p.voice_chat_id or extract_voice_chat_id(await client.get_group_info(chat_guid))
            p.voice_chat_id = vc_id
            if not vc_id:
                return await reply("⚠️ ویس‌چت فعالی یافت نشد؛ ابتدا دستور «کال» را ارسال کنید.")
            if p.current and p.current.get("file") and os.path.exists(p.current["file"]):
                p.vc_conn = await asyncio.wait_for(
                    client.voice_chat_player(chat_guid, Path(p.current["file"])),
                    timeout=20,
                )
                return await reply("✓ اتصال به ویس‌چت برقرار و پخش آغاز شد.")
            return await reply("ℹ️ ویس‌چت آماده است؛ برای شروع پخش بنویسید: پخش + نام آهنگ")
        except Exception as e:
            return await reply(f"✕ خطا در اتصال به ویس‌چت: {e}")

    if t in ("خروج", "خروج از کال", "لفت کال"):
        try:
            await stop_playback(chat_guid)
            vc_id = p.voice_chat_id or extract_voice_chat_id(await client.get_group_info(chat_guid))
            if vc_id:
                await client.leave_group_voice_chat(chat_guid, vc_id)
                p.voice_chat_id = None
                return await reply("👋 ربات از ویس‌چت خارج شد.")
            return await reply("⏹ پخش متوقف شد (ویس‌چت فعالی برای خروج ثبت نشده بود).")
        except Exception as e:
            return await reply(f"✕ خطا در خروج از ویس‌چت: {e}")

    if t in ("قطع کال", "لغو کال"):
        try:
            await stop_playback(chat_guid)
            vc_id = p.voice_chat_id or extract_voice_chat_id(await client.get_group_info(chat_guid))
            if not vc_id:
                return await reply("ℹ️ ویس‌چت فعالی یافت نشد.")
            await client.discard_voice_chat(chat_guid, vc_id)
            p.voice_chat_id = None
            return await reply("🛑 ویس‌چت گروه بسته شد.")
        except Exception as e:
            return await reply(f"✕ خطا در بستن ویس‌چت: {e}")

    if t in ("میوت همه", "آنمیوت همه"):
        return await reply(f"🎤 دستور «{t}» ثبت شد.")

    # ---------- مدیریت (مالک و ادمین) ----------
    if t == "تغییر وضعیت" and db.is_admin(user_guid):
        db.data["active"] = not db.data["active"]
        db.save()
        return await reply(f"⚙️ وضعیت ربات: {'فعال 🟢' if db.data['active'] else 'غیرفعال 🔴'}")
    if t in ("فعال", "روشن") and is_owner(user_guid):
        db.data["active"] = True
        db.save()
        return await reply("✓ ربات روشن و فعال شد 🟢")
    if t in ("غیرفعال", "خاموش") and is_owner(user_guid):
        db.data["active"] = False
        db.save()
        return await reply("✓ ربات خاموش شد 🔴")
    if t == "تنظیم تارگت" and is_owner(user_guid):
        db.data["target_group"] = chat_guid
        db.save()
        return await reply("🎯 این گروه به‌عنوان گروه هدف (تارگت) ثبت شد.")
    if t == "حذف تارگت" and is_owner(user_guid):
        db.data["target_group"] = None
        db.save()
        return await reply("✓ تارگت گروه پاک شد (حالت خودکار فعال است).")
    if t == "تارگت من" and is_owner(user_guid):
        eff_target = db.data.get("target_group") or os.getenv("TARGET_GROUP_GUID", "").strip() or "تنظیم نشده"
        return await reply(f"🎯 تارگت فعلی:\n{eff_target}")
    if t == "ادمین" and is_owner(user_guid):
        target = await get_replied_user_guid(client, chat_guid, replied_msg)
        if not target:
            return await reply("⚠️ روی پیام کاربر ریپلای کنید و بنویسید: ادمین")
        if any(str(a).lower() == str(target).lower() for a in db.data["admins"]):
            return await reply("ℹ️ این کاربر از قبل ادمین است.")
        db.data["admins"].append(target)
        db.save()
        return await reply(f"🛡 کاربر به لیست ادمین‌ها اضافه شد:\n{target}")
    if t == "لغو ادمین" and is_owner(user_guid):
        target = await get_replied_user_guid(client, chat_guid, replied_msg)
        if not target:
            return await reply("⚠️ روی پیام کاربر ریپلای کنید و بنویسید: لغو ادمین")
        before = len(db.data["admins"])
        db.data["admins"] = [a for a in db.data["admins"] if str(a).lower() != str(target).lower()]
        db.save()
        return await reply(f"✓ دسترسی ادمین لغو شد:\n{target}" if len(db.data["admins"]) < before else "ℹ️ این کاربر در لیست ادمین‌ها نبود.")
    if t == "لیست ادمین" and db.is_admin(user_guid):
        admins = "\n".join(f"• {a}" for a in db.data["admins"]) or "خالی"
        return await reply(f"🛡 لیست ادمین‌ها\n{DIV}\n{admins}")
    if t == "ویژه" and is_owner(user_guid):
        target = await get_replied_user_guid(client, chat_guid, replied_msg)
        if not target:
            return await reply("⚠️ روی پیام کاربر ریپلای کنید و بنویسید: ویژه")
        if any(str(v).lower() == str(target).lower() for v in db.data["vips"]):
            return await reply("ℹ️ این کاربر از قبل ویژه است.")
        db.data["vips"].append(target)
        db.save()
        return await reply(f"⭐ کاربر به لیست ویژه اضافه شد:\n{target}")
    if t == "حذف ویژه" and is_owner(user_guid):
        target = await get_replied_user_guid(client, chat_guid, replied_msg)
        if not target:
            return await reply("⚠️ روی پیام کاربر ریپلای کنید و بنویسید: حذف ویژه")
        before = len(db.data["vips"])
        db.data["vips"] = [v for v in db.data["vips"] if str(v).lower() != str(target).lower()]
        db.save()
        return await reply(f"✓ کاربر از لیست ویژه حذف شد:\n{target}" if len(db.data["vips"]) < before else "ℹ️ این کاربر در لیست ویژه نبود.")
    if t == "لیست ویژه" and is_owner(user_guid):
        vips = "\n".join(f"• {v}" for v in db.data["vips"]) or "خالی"
        return await reply(f"⭐ لیست کاربران ویژه\n{DIV}\n{vips}")
    if t == "انتقال مالکیت" and is_owner(user_guid):
        target = await get_replied_user_guid(client, chat_guid, replied_msg)
        if not target:
            return await reply("⚠️ روی پیام کاربر ریپلای کنید و بنویسید: انتقال مالکیت")
        db.data["pending_owner"] = target
        db.save()
        return await reply(f"👑 درخواست انتقال مالکیت ثبت شد برای:\n{target}\n\nبرای نهایی‌سازی بنویسید: تایید انتقال")
    if t == "تایید انتقال" and is_owner(user_guid):
        pending = db.data.get("pending_owner")
        if not pending:
            return await reply("ℹ️ درخواست انتقال مالکیتی ثبت نشده است.")
        db.data["owner_guid"] = pending
        db.data["pending_owner"] = None
        db.save()
        return await reply(f"👑 مالکیت با موفقیت منتقل شد به:\n{pending}")
    if t == "ویس روشن" and is_owner(user_guid):
        db.data["owner_voice"]["enabled"] = True
        db.save()
        return await reply("✓ ویس مالک روشن شد.")
    if t == "ویس خاموش" and is_owner(user_guid):
        db.data["owner_voice"]["enabled"] = False
        db.save()
        return await reply("✓ ویس مالک خاموش شد.")


# ==================== مدیریت سشن ماندگار روی Railway و اجرای اصلی ====================
def resolve_session_name(raw_name=None):
    """مدیریت هوشمند مسیر سشن روبیکا برای Railway (Volume روی /data + پشتیبانی از Base64 در Variables)."""
    name = (raw_name or os.getenv("SESSION_NAME", "music_bot")).strip() or "music_bot"
    session_dir = os.getenv("SESSION_DIR", "").strip()
    if not session_dir and "/" not in name and "\\" not in name:
        if os.path.isdir("/data") and os.access("/data", os.W_OK):
            session_dir = "/data"

    target_base = os.path.join(session_dir, name) if session_dir else name
    parent = os.path.dirname(os.path.abspath(target_base))
    if parent:
        os.makedirs(parent, exist_ok=True)

    # ۱) بازیابی خودکار سشن از متغیر محیطی RUBIKA_SESSION_B64 (برای دیپلوی بدون نیاز به لاگین تعاملی)
    b64_val = (os.getenv("RUBIKA_SESSION_B64") or os.getenv("SESSION_B64") or "").strip()
    if b64_val:
        try:
            raw_bytes = base64.b64decode(b64_val)
            ext = os.getenv("RUBIKA_SESSION_EXT", "").strip()
            if not ext:
                ext = ".rbs" if raw_bytes.startswith(b"SQLite format 3") else ".rp"
            if not ext.startswith("."):
                ext = "." + ext
            sess_file = target_base if target_base.endswith(ext) else (target_base + ext)
            if not os.path.exists(sess_file) or os.path.getsize(sess_file) == 0:
                with open(sess_file, "wb") as fp:
                    fp.write(raw_bytes)
                print(f"[Session] Restored session from env to {sess_file}", flush=True)
        except Exception as exc:
            print(f"[Session] Failed to decode RUBIKA_SESSION_B64: {exc}", flush=True)

    # ۲) انتقال خودکار سشن موجود در پوشه پروژه به /data در اولین اجرا با Volume
    if session_dir and os.path.abspath(session_dir) != os.path.abspath("."):
        for ext in (".rbs", ".rp", ".session"):
            local_cand = os.path.abspath(name + ext)
            vol_cand = os.path.abspath(target_base + ext)
            if os.path.isfile(local_cand) and not os.path.exists(vol_cand):
                try:
                    shutil.copy2(local_cand, vol_cand)
                    print(f"[Session] Migrated {local_cand} -> {vol_cand}", flush=True)
                except OSError as exc:
                    print(f"[Session] Migration skipped: {exc}", flush=True)

    return target_base


def _collect_active_keep_paths():
    keep = []
    for p in PLAYERS.values():
        cur_f = (p.current or {}).get("file")
        if cur_f:
            keep.append(cur_f)
        for q_item in p.queue:
            if isinstance(q_item, dict) and q_item.get("file"):
                keep.append(q_item["file"])
    for st in ACTIVE_TASKS.values():
        for cpath in (st.get("radio_cleanup") or ()):
            if cpath:
                keep.append(cpath)
        if st.get("radio_prefetch_path"):
            keep.append(st["radio_prefetch_path"])
    return keep


async def shutdown_all_playbacks():
    """بستن امن تمام ویس‌چت‌ها، پراسس‌های رادیو و تسک‌های پس‌زمینه هنگام SIGTERM از Railway."""
    chat_ids = list(set(list(ACTIVE_TASKS.keys()) + list(PLAYERS.keys())))
    for cg in chat_ids:
        try:
            await asyncio.wait_for(stop_playback(cg, record_history=False), timeout=4)
        except Exception:
            pass
    for task in list(BG_TASKS):
        if not task.done():
            task.cancel()
    if BG_TASKS:
        await asyncio.gather(*list(BG_TASKS), return_exceptions=True)
    with RADIO_RELAYS_LOCK:
        tokens = list(RADIO_RELAYS.keys())
    for tk in tokens:
        unregister_radio_relay(tk)
    try:
        db.save()
    except Exception:
        pass


class KeepAliveHandler(BaseHTTPRequestHandler):
    def _build_body(self):
        with RADIO_RELAYS_LOCK:
            relays_count = len(RADIO_RELAYS)
        payload = {
            "status": "ok",
            "version": "v2.15_clean_meta",
            "uptime_sec": int(time.time() - BOT_START_TS),
            "active_playbacks": len(ACTIVE_TASKS),
            "active_radio_relays": relays_count,
            "poll_ok": HEALTH_STATE["poll_ok"],
        }
        return json.dumps(payload).encode("utf-8")

    def do_GET(self):
        clean_path = (self.path or "/").split("?", 1)[0]
        if clean_path.startswith("/radio/"):
            token = clean_path[len("/radio/"):].removesuffix(".mp3").strip("/")
            with RADIO_RELAYS_LOCK:
                relay = RADIO_RELAYS.get(token)
            if not relay:
                self.send_response(404)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Type", "audio/mpeg")
            self.send_header("Cache-Control", "no-cache, no-store")
            self.send_header("Connection", "close")
            self.end_headers()
            try:
                for chunk in relay.iter_chunks():
                    self.wfile.write(chunk)
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError, OSError):
                pass
            return

        if clean_path in ("/", "/health", "/healthz", "/ping"):
            body = self._build_body()
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        else:
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()

    def do_HEAD(self):
        clean_path = (self.path or "/").split("?", 1)[0]
        if clean_path.startswith("/radio/"):
            token = clean_path[len("/radio/"):].removesuffix(".mp3").strip("/")
            with RADIO_RELAYS_LOCK:
                exists = token in RADIO_RELAYS
            self.send_response(200 if exists else 404)
            if exists:
                self.send_header("Content-Type", "audio/mpeg")
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", "0")
        self.end_headers()

    def log_message(self, format, *args):
        pass


def start_keep_alive_server(port=None):
    global HTTP_SERVER_PORT
    bind_port = int(port or HTTP_SERVER_PORT)
    server = ThreadingHTTPServer(("0.0.0.0", bind_port), KeepAliveHandler)
    HTTP_SERVER_PORT = server.server_address[1]
    print(f"Healthcheck & Radio Relay server listening on 0.0.0.0:{HTTP_SERVER_PORT} (/health, /radio)...", flush=True)
    server.serve_forever()


if __name__ == "__main__":
    from rubpy import Client

    session_name = resolve_session_name(os.getenv("SESSION_NAME", "music_bot"))
    TARGET_GROUP_GUID = os.getenv("TARGET_GROUP_GUID", "").strip()
    POLL_INTERVAL = max(0.8, float(os.getenv("POLL_INTERVAL", "1.5") or 1.5))
    CHAT_LIST_CACHE_TTL = 45.0
    MAINTENANCE_INTERVAL = 600.0

    async def poll_loop(client, stop_event):
        last_num_ids = {}
        seen_ids = {}
        cached_chats = []
        cached_chats_exp = 0.0
        next_cleanup = time.monotonic() + MAINTENANCE_INTERVAL
        consecutive_errors = 0
        print(f"Bot is running in HTTP Polling mode (session={session_name})...", flush=True)

        while not stop_event.is_set():
            try:
                now_mono = time.monotonic()

                # پاک‌سازی دوره‌ای فایل‌های موقت و آزادسازی حافظه رم روی Railway
                if now_mono >= next_cleanup:
                    next_cleanup = now_mono + MAINTENANCE_INTERVAL
                    try:
                        removed = await asyncio.to_thread(
                            cleanup_downloads,
                            DOWNLOAD_DIR,
                            None,
                            1800,
                            _collect_active_keep_paths(),
                        )
                        if removed:
                            print(f"[Maintenance] Removed {removed} old files from {DOWNLOAD_DIR}", flush=True)
                        gc.collect()
                    except Exception:
                        pass

                chats = []
                # اولویت با تارگت ثبت‌شده در دیتابیس (تنظیم تارگت)، سپس متغیر محیطی، سپس کش لیست چت‌ها
                if db.data.get("target_group"):
                    chats.append(db.data["target_group"])
                elif TARGET_GROUP_GUID:
                    chats.append(TARGET_GROUP_GUID)
                else:
                    if now_mono >= cached_chats_exp or not cached_chats:
                        chats_data = to_plain_dict(await client.get_chats()) or {}
                        chat_list = chats_data.get("chats") or chats_data.get("data", {}).get("chats") or []
                        found = []
                        for ch in chat_list:
                            og = ch.get("object_guid") if isinstance(ch, dict) else None
                            if og and str(og).startswith("g0"):
                                found.append(og)
                                if len(found) >= 5:
                                    break
                        cached_chats = found
                        cached_chats_exp = now_mono + CHAT_LIST_CACHE_TTL
                    chats = list(cached_chats)

                for chat_guid in chats:
                    if stop_event.is_set():
                        break
                    try:
                        data = to_plain_dict(await client.get_messages(chat_guid, max_id=None, limit=8)) or {}
                        msgs = data.get("messages") or data.get("data", {}).get("messages") or []
                        if not msgs:
                            continue

                        if chat_guid not in seen_ids:
                            seen_dq = deque(maxlen=200)
                            max_num = 0
                            for m in msgs:
                                if not isinstance(m, dict):
                                    continue
                                mid = str(m.get("message_id") or "")
                                if mid:
                                    seen_dq.append(mid)
                                    if mid.isdigit():
                                        max_num = max(max_num, int(mid))
                            seen_ids[chat_guid] = seen_dq
                            last_num_ids[chat_guid] = max_num
                            continue

                        seen_dq = seen_ids[chat_guid]
                        max_num = last_num_ids.get(chat_guid, 0)

                        ordered_msgs = sorted(
                            (m for m in msgs if isinstance(m, dict) and m.get("message_id")),
                            key=lambda m: int(str(m["message_id"])) if str(m["message_id"]).isdigit() else 0,
                        )

                        for msg in ordered_msgs:
                            mid = str(msg.get("message_id") or "")
                            if not mid or mid in seen_dq or mid in BOT_SENT_IDS:
                                continue
                            if mid.isdigit():
                                num_id = int(mid)
                                if num_id <= max_num:
                                    continue
                                max_num = num_id
                            seen_dq.append(mid)

                            text = msg.get("text")
                            author = msg.get("author_object_guid") or msg.get("author_guid")
                            if not text:
                                continue

                            async def _run_cmd(cg=chat_guid, r_to=mid, txt=text, auth=author, rmid=msg.get("reply_to_message_id")):
                                async def _reply(content):
                                    sent = await client.send_message(cg, content, reply_to_message_id=r_to)
                                    _remember_bot_msg(sent)
                                    return sent
                                try:
                                    await handle_command(_reply, txt, auth, replied_msg=rmid, chat_guid=cg, client=client)
                                except Exception as cmd_err:
                                    print(f"[CMD ERROR] ({txt}): {cmd_err}", flush=True)

                            _track_bg_task(_run_cmd())

                        last_num_ids[chat_guid] = max_num
                    except Exception as chat_err:
                        print(f"[CHAT ERROR] {chat_guid}: {chat_err}", flush=True)

                consecutive_errors = 0
                HEALTH_STATE["poll_ok"] = True
                HEALTH_STATE["last_poll_ts"] = time.time()
                HEALTH_STATE["errors"] = 0
                sleep_sec = POLL_INTERVAL
            except Exception as e:
                consecutive_errors += 1
                HEALTH_STATE["poll_ok"] = False
                HEALTH_STATE["errors"] = consecutive_errors
                sleep_sec = min(15.0, POLL_INTERVAL * (2 ** min(consecutive_errors, 4)))
                print(f"[POLL ERROR #{consecutive_errors}] {e} (retry in {sleep_sec:.1f}s)", flush=True)

            try:
                await asyncio.wait_for(stop_event.wait(), timeout=sleep_sec)
            except asyncio.TimeoutError:
                pass



    async def main():
        stop_event = asyncio.Event()
        loop = asyncio.get_running_loop()

        def _trigger_shutdown(sig_name):
            if not stop_event.is_set():
                print(f"[Shutdown] Received {sig_name}; cleaning up active playbacks and DB...", flush=True)
                stop_event.set()

        for sig in (signal.SIGTERM, signal.SIGINT):
            try:
                loop.add_signal_handler(sig, _trigger_shutdown, sig.name)
            except (NotImplementedError, RuntimeError):
                pass

        try:
            async with Client(name=session_name) as client:
                await poll_loop(client, stop_event)
        finally:
            await shutdown_all_playbacks()
            print("[Shutdown] Clean exit complete.", flush=True)

    threading.Thread(target=start_keep_alive_server, daemon=True).start()
    asyncio.run(main())
