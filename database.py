import copy
import json
import os
import tempfile
import threading
import time


def _load_dotenv(env_path=".env"):
    """بارگذاری سبک فایل .env بدون نیاز به کتابخانه اضافه (متغیرهای محیطی سیستم اولویت دارند)."""
    if not os.path.isfile(env_path):
        return
    try:
        with open(env_path, "r", encoding="utf-8") as f:
            for raw_line in f:
                line = raw_line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                key, val = line.split("=", 1)
                key = key.strip()
                val = val.strip().strip('"').strip("'")
                if key and key not in os.environ:
                    os.environ[key] = val
    except OSError:
        pass


_load_dotenv()

# اگر DB_PATH ست شده باشد همان را می‌گیرد؛ وگرنه در صورت وجود Volume روی /data ذخیره می‌کند
DB_FILE = os.getenv(
    "DB_PATH",
    "/data/bot_data.json" if os.path.isdir("/data") else "bot_data.json",
).strip() or "bot_data.json"

# سازنده ربات (ثابت یا از متغیر محیطی)
CREATOR_GUID = os.getenv("CREATOR_GUID", "U0HZiTa0fea1fad0451d56141e797be9").strip()

_SAVE_LOCK = threading.RLock()

DEFAULT_DATA = {
    "owner_guid": None,
    "pending_owner": None,
    "admins": [],
    "vips": [],
    "target_group": None,
    "active": True,
    "owner_gif": {"file_id": None, "caption": ""},
    "owner_voice": {"file_id": None, "enabled": False},
    "playlists": {},
    "game_scores": {},
    "group_charges": {},
    "group_meta": {},
    "send_audio_file": {},
    "custom_radios": [],
}


def _norm(guid):
    return str(guid).strip().lower() if guid else ""


def _sanitize_data(raw):
    """تضمین سلامت ساختار دیتای بارگذاری‌شده در برابر کلیدهای ناقص یا تایپ اشتباه."""
    data = raw if isinstance(raw, dict) else {}
    for k, default_val in DEFAULT_DATA.items():
        if k not in data:
            data[k] = copy.deepcopy(default_val)
        elif default_val is not None and not isinstance(data[k], type(default_val)):
            data[k] = copy.deepcopy(default_val)
        elif isinstance(default_val, dict):
            for sk, sv in default_val.items():
                data[k].setdefault(sk, copy.deepcopy(sv))
    return data


class Database:
    def __init__(self, path=None):
        self.path = path or DB_FILE
        parent = os.path.dirname(os.path.abspath(self.path))
        if parent:
            os.makedirs(parent, exist_ok=True)
        self.data = self._load()
        # در دیتای قدیمی، سازنده به عنوان مالک ذخیره شده بود
        if _norm(self.data.get("owner_guid")) == _norm(CREATOR_GUID):
            self.data["owner_guid"] = None
            try:
                self.save()
            except OSError:
                pass

    def _load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                return _sanitize_data(loaded)
            except (json.JSONDecodeError, OSError, ValueError) as exc:
                backup = f"{self.path}.corrupt.{int(time.time())}"
                try:
                    os.replace(self.path, backup)
                    print(f"[DB] Corrupted database backed up to {backup}: {exc}", flush=True)
                except OSError:
                    print(f"[DB] Failed to load database ({exc}); resetting to defaults.", flush=True)
        return copy.deepcopy(DEFAULT_DATA)

    def save(self):
        """ذخیره اتمیک و Thread-Safe برای جلوگیری از خرابی فایل JSON هنگام قطع ناگهانی."""
        parent = os.path.dirname(os.path.abspath(self.path))
        os.makedirs(parent, exist_ok=True)
        tmp_path = None
        with _SAVE_LOCK:
            payload = json.dumps(self.data, ensure_ascii=False, indent=2)
            try:
                fd, tmp_path = tempfile.mkstemp(prefix=".bot-data-", suffix=".tmp", dir=parent)
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    f.write(payload)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp_path, self.path)
                tmp_path = None
            finally:
                if tmp_path and os.path.exists(tmp_path):
                    try:
                        os.unlink(tmp_path)
                    except OSError:
                        pass

    def is_creator(self, guid):
        return bool(guid) and _norm(guid) == _norm(CREATOR_GUID)

    def is_owner(self, guid):
        # سازنده همه دسترسی‌های مالک را هم دارد
        if not guid:
            return False
        return self.is_creator(guid) or _norm(guid) == _norm(self.data.get("owner_guid"))

    def is_admin(self, guid):
        if not guid:
            return False
        g = _norm(guid)
        return self.is_owner(guid) or any(_norm(a) == g for a in self.data.get("admins", []))

    def is_vip(self, guid):
        if not guid:
            return False
        g = _norm(guid)
        return self.is_admin(guid) or any(_norm(v) == g for v in self.data.get("vips", []))

    # --- تنظیم ارسال فایل MP3 به تفکیک گروه ---
    def is_send_audio_enabled(self, group_guid):
        if not group_guid:
            return True
        prefs = self.data.get("send_audio_file", {})
        return bool(prefs.get(_norm(group_guid), True))

    def set_send_audio_enabled(self, group_guid, enabled):
        g = _norm(group_guid)
        if not g:
            return
        with _SAVE_LOCK:
            prefs = self.data.setdefault("send_audio_file", {})
            prefs[g] = bool(enabled)
            self.save()

    # --- شارژ / اعتبار گروه ---
    def charge_group(self, group_guid, days):
        """شارژ یا تمدید گروه به تعداد روز مشخص"""
        g = _norm(group_guid)
        if not g:
            return None
        with _SAVE_LOCK:
            charges = self.data.setdefault("group_charges", {})
            meta = self.data.setdefault("group_meta", {})
            now = time.time()
            current_exp = float(charges.get(g, 0) or 0)
            base_time = current_exp if current_exp > now else now
            new_exp = base_time + (int(days) * 86400)
            charges[g] = new_exp

            g_meta = meta.setdefault(g, {})
            if not g_meta.get("installed_at"):
                g_meta["installed_at"] = now
            g_meta["last_charge_at"] = now
            self.save()
            return new_exp

    def get_group_charge_info(self, group_guid):
        """برگرداندن اطلاعات کامل اشتراک گروه (انقضا، تاریخ نصب، آخرین شارژ)"""
        g = _norm(group_guid)
        charges = self.data.get("group_charges", {})
        meta = self.data.get("group_meta", {}).get(g, {})
        exp = float(charges.get(g, 0) or 0)
        rem = max(0.0, exp - time.time())
        return {
            "exp": exp,
            "remaining_sec": rem,
            "installed_at": meta.get("installed_at") or None,
            "last_charge_at": meta.get("last_charge_at") or None,
        }

    def remove_group_charge(self, group_guid):
        """حذف شارژ گروه"""
        g = _norm(group_guid)
        with _SAVE_LOCK:
            charges = self.data.setdefault("group_charges", {})
            if g in charges:
                del charges[g]
                self.save()
                return True
            return False

    def get_group_charge_remaining(self, group_guid):
        """برگرداندن زمان باقی‌مانده شارژ گروه بر حسب ثانیه (۰ اگر منقضی یا شارژ نشده)"""
        g = _norm(group_guid)
        charges = self.data.get("group_charges", {})
        exp = float(charges.get(g, 0) or 0)
        return max(0.0, exp - time.time())

    def is_group_charged(self, group_guid):
        """بررسی فعال بودن شارژ گروه"""
        return self.get_group_charge_remaining(group_guid) > 0

    # --- ایستگاه‌های رادیویی سفارشی ---
    def get_custom_radios(self):
        items = self.data.get("custom_radios", [])
        return [dict(x) for x in items if isinstance(x, dict) and x.get("name") and x.get("url")]

    def add_custom_radio(self, name, url):
        clean_name = str(name or "").strip()
        clean_url = str(url or "").strip()
        if not clean_name or not clean_url:
            return False
        with _SAVE_LOCK:
            radios = self.data.setdefault("custom_radios", [])
            low_name = clean_name.lower()
            for item in radios:
                if isinstance(item, dict) and str(item.get("name", "")).strip().lower() == low_name:
                    item["name"] = clean_name
                    item["url"] = clean_url
                    self.save()
                    return True
            radios.append({"name": clean_name, "url": clean_url})
            self.save()
            return True

    def remove_custom_radio(self, target):
        key = str(target or "").strip()
        if not key:
            return None
        with _SAVE_LOCK:
            radios = self.data.setdefault("custom_radios", [])
            if key.isdigit():
                idx = int(key) - 1
                if 0 <= idx < len(radios):
                    removed = radios.pop(idx)
                    self.save()
                    return removed.get("name") or key
            low_key = key.lower()
            for idx, item in enumerate(radios):
                if isinstance(item, dict) and str(item.get("name", "")).strip().lower() == low_key:
                    removed = radios.pop(idx)
                    self.save()
                    return removed.get("name") or key
        return None
