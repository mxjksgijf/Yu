# Yyrz Music Bot V2 (Optimized)

نسخه بازبینی، خطایابی و بهینه‌سازی‌شده ربات موزیک روبیکا با پشتیبانی از چندگروهی، صف پخش خودکار، اکولایزر زنده و ذخیره اتمیک دیتابیس.

## قابلیت‌ها
- مدیریت مستقل وضعیت پخش، صف، تاریخچه، اکولایزر و قفل FX به تفکیک هر گروه
- پخش خودکار آهنگ بعدی در صف، تکرار تک‌آهنگ، تکرار لیست و پخش تصادفی (Shuffle)
- افزودن به صف با دستور `افزودن به صف + نام/لینک` یا ریپلای
- جست‌وجو و دانلود هوشمند از YouTube، SoundCloud، Spotify، Parssource، GFw Music، Deezer، iTunes و Google Programmable Search
- تبدیل و افکت صوتی اتمیک با FFmpeg (ولوم، بیس، تریبل، سرعت 0.5x تا 5x، کیفیت و افکت 8D)
- ذخیره اتمیک و Thread-Safe دیتابیس JSON با بازیابی خودکار در برابر خرابی فایل و بارگذاری خودکار `.env`

## نصب و اجرا
```bash
python -m venv .venv
. .venv/bin/activate
pip install -r requirements.txt
cp .env.example .env
sh start.sh
```
سیستم‌عامل باید `ffmpeg` و `ffprobe` را در `PATH` داشته باشد.

## دیپلوی در Railway / Docker
`Dockerfile` آماده است و `ffmpeg` را نصب می‌کند. برای ماندگاری دیتابیس، یک Volume روی `/data` متصل و `DB_PATH=/data/bot_data.json` تنظیم کنید.
