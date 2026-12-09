#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
أتمتة إنتاج ريلز علم النفس (1080x1920) ونشرها عبر Make.com

الخطوات:
  1. قراءة رقم الصف من state/<TABLE>/progress.txt وسحب الصف من الجدول tables/<TABLE>.xlsx أو .csv.
  2. المشهد الأول: صورة من Cloudflare Workers AI (flux-1-schnell). بقية المشاهد والختام: مقاطع
     من Pexels/Pixabay بكلمات الجدول (ثم كلمات عامة)، تُقصّ 9:16 وتُسرَّع وتُلوَّن.
  3. بناء طبقة نص شفافة مستقلة لكل مشهد (PNG RGBA).
  4. مونتاج FFmpeg: حركة عشوائية + انتقالات عشوائية + النص + الغبار + الصوت.
  5. رفع الفيديو إلى GitHub Releases (يُحذف بعد 24 ساعة) وإرسال رابطه إلى Make.com.
  6. تحديث progress.txt بعد نجاح الإرسال فقط.

متغيرات البيئة:
  TABLE                 اسم الجدول (الافتراضي master) ← tables/<TABLE>.xlsx أو .csv، وحالته في state/<TABLE>/
  CF_ACCOUNT_ID, CF_API_TOKEN, MAKE_WEBHOOK_URL   (من GitHub Secrets)
  PEXELS_API_KEY, PIXABAY_API_KEY   (مفتاح واحد على الأقل لجلب مقاطع الفيديو)
  APPEND_CREDITS=1      (اختياري) يضيف أسماء المصوّرين إلى نهاية الوصف
  CF_MODEL, CF_STEPS    (اختياري) نموذج الصور وخطواته؛ الافتراضي flux-1-schnell بـ4 خطوات (الأرخص)
  LIBRARY_MAX           (اختياري) أقصى عدد صور في مكتبة الصور الاحتياطية library/ (الافتراضي 150)
  DELIVERY_MODE         link (الافتراضي: رابط عبر GitHub Releases) | file (إرسال الملف نفسه إلى Make)
  RETENTION_HOURS       مدة بقاء الفيديو على GitHub بالساعات (الافتراضي 24)
  LINK_TARGET_MB        الحجم المفضّل للفيديو في وضع الرابط (الافتراضي 3 ميجابايت)
  LINK_MAX_MB           السقف الصارم لحجم الفيديو (الافتراضي 5 ميجابايت)
  MIN_VIDEO_KBPS        أدنى معدل بت للصورة بدقة 1080 (الافتراضي 900)؛ يُتجاوز الحجم المفضّل لأجله حتى السقف
  RELEASES_REPO / RELEASES_TOKEN   (اختياري) مستودع عام منفصل للفيديوهات بدل مستودع المشروع
  MAKE_MAX_PAYLOAD_MB   (وضع file فقط، الافتراضي 5 = حد Make.com للـ Webhook)
  SEND_COVER=1          (اختياري) إرسال الغلاف أيضاً كملف/رابط منفصل
  DUST_BLEND_MODE       (اختياري، الافتراضي screen)
  MOCK_IMAGES=1         (اختياري، للتجربة: صور وهمية بدون Cloudflare)
  NO_UPLOAD=1           (اختياري، للتجربة: لا رفع ولا إرسال ولا تحديث للتقدم)

التشغيل:  python main.py            ← إنتاج فيديو ونشره
          python main.py --cleanup  ← حذف الفيديوهات المنتهية من GitHub فقط
"""

import base64
import io
import math
import os
import random
import re
import shutil
import subprocess
import sys
import time
import unicodedata
from datetime import datetime, timedelta, timezone
from pathlib import Path

import arabic_reshaper
import pandas as pd
import requests
import stock
from fontTools.ttLib import TTFont
from PIL import Image, ImageChops, ImageDraw, ImageFilter, ImageFont

try:
    from bidi.algorithm import get_display
except ImportError:  # إصدارات python-bidi الأحدث
    from bidi import get_display

# ----------------------------------------------------------------------------
# الإعدادات العامة
# ----------------------------------------------------------------------------
ROOT = Path(__file__).resolve().parent
TABLES_DIR = ROOT / "tables"
ASSETS_DIR = ROOT / "assets"
MUSIC_DIR = ROOT / "music"
SFX_DIR = ROOT / "sfx"
OUT_DIR = ROOT / "output"
WORK_DIR = OUT_DIR / "work"
TABLE = os.getenv("TABLE", "master").strip() or "master"   # عدة جداول في مشروع واحد: لكل جدول حالته
if not re.fullmatch(r"[A-Za-z0-9_-]+", TABLE):
    sys.exit(f"\n❌ اسم الجدول «{TABLE}» غير صالح: استعمل أحرفاً لاتينية وأرقاماً و - و _ فقط.")
STATE_DIR = ROOT / "state" / TABLE     # progress.txt و used_clips.txt و last_music.txt لهذا الجدول
PROGRESS_FILE = STATE_DIR / "progress.txt"

FONTS_DIR = ASSETS_DIR / "fonts"    # كل الخطوط هنا؛ يُختار لكل كلمة أول خط يغطي أحرفها (بترتيب اسم الملف)
LEGACY_FONT = ASSETS_DIR / "font.ttf"   # (قديم) يُستعمل كآخر احتياط إن وُجد
LAST_MUSIC_FILE = STATE_DIR / "last_music.txt"   # آخر مقطوعة استُخدمت (كي لا تتكرر في فيديوهين متتاليين)
AUDIO_EXTS = {".mp3", ".wav", ".m4a", ".aac", ".ogg", ".flac"}
DUST_PATH = ASSETS_DIR / "dust.mp4"

W, H, FPS = 1080, 1920, 30
BG_W, BG_H = W * 2, H * 2          # دقة الصورة قبل التحريك (لتقليل الاهتزاز)
MAX_SCENES = 6

# --- التوقيت ---
HOOK_DURATION = 4.0                 # المشهد الأول ثابت
OUTRO_MIN_DURATION = 4.0            # المشهد الختامي: بين 4 و4.2 ثانية
OUTRO_MAX_DURATION = 4.2
WORD_SEC = 0.27
BASE_SEC = 0.7
MIN_SCENE = 2.4
MAX_SCENE = 4.3
FADE_IN = 0.25
FADE_OUT = 0.2
# مجموعة الانتقالات: يُختار منها عشوائياً لكل انتقال في كل فيديو (دون تكرار النوع نفسه مرتين متتاليتين)
# (اسم xfade, المدة بالثواني):  fade تلاشي | fadeblack وميض أسود | slidedown سقوط | slideup صعود
#   slideleft / slideright تمرير | wipedown / wipeleft مسح.  أنواع أخرى: circleopen, zoomin, pixelize, radial
TRANSITION_POOL = [
    ("fade", 0.5), ("fadeblack", 0.5), ("slidedown", 0.5), ("slideup", 0.5),
    ("slideleft", 0.5), ("slideright", 0.5), ("wipedown", 0.5), ("wipeleft", 0.5),
]
LOOP_BLEND = 0.4                    # مدة الذوبان من آخر مشهد إلى أول إطار (حلقة بلا شاشة سوداء)

# --- Ken Burns ---
ZOOM_AMOUNT = 0.14                  # مقدار التكبير/التصغير
PAN_ZOOM = 1.18                     # التكبير الثابت أثناء الإزاحة
RANDOM_SEED = os.getenv("RANDOM_SEED", "").strip()   # اختياري: لتثبيت العشوائية عند التجربة

# حركات الكاميرا: (التكبير، موضع x، موضع y) في البداية ← النهاية. المواضع 0..1 (0.5 = المنتصف)
_Z0, _Z1 = 1.0, 1.0 + ZOOM_AMOUNT
MOTIONS = {
    "zoom_in":    ((_Z0, .5, .5), (_Z1, .5, .5)),               # تقريب
    "zoom_out":   ((_Z1, .5, .5), (_Z0, .5, .5)),               # تبعيد
    "pan_right":  ((PAN_ZOOM, 0., .5), (PAN_ZOOM, 1., .5)),     # إزاحة أفقية لليمين
    "pan_left":   ((PAN_ZOOM, 1., .5), (PAN_ZOOM, 0., .5)),     # إزاحة أفقية لليسار
    "pan_up":     ((PAN_ZOOM, .5, 1.), (PAN_ZOOM, .5, 0.)),     # إزاحة للأعلى
    "pan_down":   ((PAN_ZOOM, .5, 0.), (PAN_ZOOM, .5, 1.)),     # إزاحة للأسفل
    "zoom_in_tl": ((_Z0, .5, .5), (_Z1 + .02, .15, .2)),        # تقريب نحو الأعلى-يسار
    "zoom_in_br": ((_Z0, .5, .5), (_Z1 + .02, .85, .8)),        # تقريب نحو الأسفل-يمين
}

# --- النص ---
GOLD = (255, 205, 75)
WHITE = (255, 255, 255)
HOOK_FONT_SIZE = 92
BODY_FONT_SIZE = 70
MIN_FONT_SIZE = 40
LINE_SPACING = 1.5
# معامل حجم لكل خط (يُطابَق باسم الملف) كي تتساوى العربية مع اللاتينية بصرياً عند نفس الحجم
FONT_SCALES = {"amiri": 1.12}
BASELINE_FRAC = 1.05                # موضع خط الأساس داخل السطر (نسبة من حجم الخط)
MAX_TEXT_W = 780                    # عرض النص (هوامش جانبية 150 بكسل لكل جهة)
MAX_BLOCK_H = 820
TEXT_CENTER_Y = 0.50                # مركز كتلة النص (نسبة من الارتفاع)
# المشاهد 2+: الكلمات التي قبل النقطتين (:) تُلوَّن بالأصفر والباقي أبيض
PANEL_MARGIN = 120                  # هامش جانبي لبطاقة الختام

# تمييز كلمة عشوائية في كل مشهد (2 فما فوق): لون واحد لكل فيديو يتغير من فيديو لآخر
# (الاسم، اللون). يُختار بحسب رقم الفيديو فلا يتكرر اللون في فيديوهين متتاليين.
HIGHLIGHT_MODE = "random"           # random = كلمة عشوائية | colon = الكلمات التي قبل النقطتين (:)
HIGHLIGHTS = [
    ("yellow", (255, 225, 40)), ("red", (255, 70, 70)), ("cyan", (70, 225, 255)),
    ("lime", (150, 255, 90)), ("orange", (255, 160, 50)), ("pink", (255, 100, 200)),
    ("violet", (190, 130, 255)), ("sky", (110, 180, 255)),
]
# بطاقة الختام: لون جديد لكل فيديو. clash = ألوان تمييز لا تُقرأ فوق هذه البطاقة
CARDS = [
    {"name": "red", "top": (240, 32, 42), "bottom": (145, 6, 14), "border": (255, 140, 140),
     "glow": (255, 25, 40), "clash": {"red", "orange", "pink"}},
    {"name": "blue", "top": (52, 120, 255), "bottom": (12, 50, 170), "border": (150, 195, 255),
     "glow": (40, 110, 255), "clash": {"sky", "cyan"}},
    {"name": "purple", "top": (160, 70, 240), "bottom": (75, 22, 150), "border": (205, 160, 255),
     "glow": (150, 60, 235), "clash": {"violet", "pink"}},
    {"name": "emerald", "top": (34, 190, 112), "bottom": (8, 98, 58), "border": (150, 235, 190),
     "glow": (30, 200, 120), "clash": {"lime"}},
    {"name": "orange", "top": (255, 140, 35), "bottom": (175, 62, 6), "border": (255, 205, 150),
     "glow": (255, 130, 30), "clash": {"orange", "yellow", "red"}},
    {"name": "magenta", "top": (240, 55, 155), "bottom": (140, 10, 82), "border": (255, 160, 210),
     "glow": (240, 50, 150), "clash": {"pink", "red", "violet"}},
    {"name": "teal", "top": (25, 190, 210), "bottom": (6, 95, 115), "border": (150, 235, 245),
     "glow": (20, 190, 215), "clash": {"cyan", "sky", "lime"}},
]

# --- حركات النص (دخول وخروج) تُختار عشوائياً لكل مشهد ---
TEXT_FX = ["rise", "fall", "slide_left", "slide_right", "zoom"]
TEXT_IN_DUR = 0.45                  # مدة حركة الدخول (ثانية)
TEXT_FADE_IN = 0.30
FX_SLIDE_IN, FX_SLIDE_OUT = 80, 50  # إزاحة رأسية بالبكسل (دخول/خروج)
FX_SIDE_IN, FX_SIDE_OUT = 140, 80   # إزاحة أفقية بالبكسل
FX_ZOOM_IN, FX_ZOOM_OUT = 0.14, 0.06   # تغيّر الحجم عند الدخول/الخروج
# نص الختام الاحتياطي إن كان عمود «الختام» فارغاً (الإيموجي لا يُرسم داخل الفيديو؛ ضعه في الوصف)
OUTRO_FALLBACK_TEXT = "تابع الصفحة لمزيد من أسرار علم النفس"
OUTRO_FONT_SIZE = 58
OUTRO_TEXT_W = 720
OUTRO_PAD_X = 60
OUTRO_PAD_Y = 62
OUTRO_RADIUS = 52
STROKE = 3
SHADOW_DX, SHADOW_DY, SHADOW_BLUR = 4, 7, 10
BAR_COLOR = (255, 214, 10)          # الشريط الأصفر اللامع تحت العنوان
BAR_CORE = (255, 238, 120)
BAR_HEIGHT = 14
BAR_GAP = 12
BAR_GLOW_BLUR = 20
GRAD_ALPHA = 0.72                   # أقصى عتامة للتدرج الأسود
GRAD_PAD = 150
GRAD_RAMP = 190

# --- مقاطع الفيديو (Pexels/Pixabay) ---
CLIP_SPEED = 1.2                    # تسريع المقاطع قليلاً
CLIP_MARGIN = 0.6                   # ثوانٍ إضافية تُطلب من المقطع كاحتياط
VBG_W, VBG_H = W * 3 // 2, H * 3 // 2   # دقة العمل قبل التحريك (1.5× لتقليل الاهتزاز)
# فلتر الألوان الموحّد (داكن بارد): تباين أعلى، تشبّع أقل، ميل خفيف للأزرق
GRADE = ("eq=contrast=1.12:saturation=0.82:gamma=0.96:brightness=-0.02,"
         "colorbalance=rs=-0.03:bs=0.06:rm=-0.02:bm=0.04:bh=0.03")
HISTORY_FILE = STATE_DIR / "used_clips.txt"   # مقاطع استُخدمت سابقاً (يُحفظ مع progress.txt)
APPEND_CREDITS = os.getenv("APPEND_CREDITS", "").strip() in ("1", "true", "yes")

# --- الغبار ---
DUST_OPACITY = 0.28
DUST_BLEND_MODE = os.getenv("DUST_BLEND_MODE", "screen").strip() or "screen"

# --- الصوت ---
MUSIC_VOLUME = 0.32
MUSIC_FADE_IN = 0.2                 # تلاشٍ قصير جداً عند البداية والنهاية كي لا يُسمع قطع عند التكرار
MUSIC_FADE_OUT = 0.6
SFX_VOLUME = 0.015                  # 1.5% من مستوى المؤثر الأصلي؛ والموسيقى تبقى ثابتة (لا خفض عند المؤثر)
SFX_MAX_LEN = 2.0                   # أقصى طول لمقطع المؤثر (ثانية)
SFX_OFFSET_MS = 0                   # إزاحة المؤثر عن لحظة الانتقال (بالميلي ثانية)

# --- الإرسال ---
MAKE_MAX_MB = float(os.getenv("MAKE_MAX_PAYLOAD_MB", "5"))
PAYLOAD_SAFETY = 0.92
PAYLOAD_OVERHEAD = 30_000           # تقدير لحجم الحقول النصية والـ multipart
AUDIO_KBPS = 192                    # الفيديو الأصلي عالي الجودة
UPLOAD_AUDIO_KBPS = 96              # عند ضغط الفيديو للرفع: صوت أخف = بتات أكثر للصورة
LOW_W, LOW_H = 720, 1280            # الدقة البديلة للفيديوهات الطويلة
# إن كان معدل بت الفيديو الممكن بدقة 1080 أقل من هذا الرقم (kbps) يُحوَّل الفيديو إلى 720×1280
MIN_KBPS_1080 = float(os.getenv("MIN_KBPS_1080", "1300"))
# الغلاف مدموج داخل الفيديو دائماً؛ SEND_COVER=1 يرسله أيضاً كملف منفصل باسم cover
SEND_COVER = os.getenv("SEND_COVER", "").strip() in ("1", "true", "yes")

# --- طريقة التسليم إلى Make: link = رابط الفيديو على GitHub Releases | file = الملف نفسه ---
DELIVERY_MODE = (os.getenv("DELIVERY_MODE", "link").strip().lower() or "link")
# الأحجام بالميجابايت العشرية (1MB = مليون بايت) لتبقى آمنة تحت حد 5MB أياً كان تعريفه
LINK_TARGET_MB = float(os.getenv("LINK_TARGET_MB", "3"))     # الحجم المفضّل
LINK_MAX_MB = float(os.getenv("LINK_MAX_MB", "5"))           # سقف صارم لا يُتجاوز
MIN_VIDEO_KBPS = float(os.getenv("MIN_VIDEO_KBPS", "900"))   # أدنى جودة للصورة بدقة 1080
EMBED_COVER_W, EMBED_COVER_H = 720, 1280                     # الغلاف المدموج أخف كي لا يستهلك الحجم
RETENTION_HOURS = float(os.getenv("RETENTION_HOURS", "24"))  # مدة بقاء الفيديو على GitHub
RUN_CLEANUP_GRACE_HOURS = 0.5       # هامش عند التنظيف أثناء التشغيل (كي لا يبقى فيديو الأمس 48 ساعة)
RELEASE_PREFIX = "reel-"            # لا يُحذف إلا ما تبدأ وسومه بهذه البادئة
GITHUB_API = os.getenv("GITHUB_API_URL", "https://api.github.com").rstrip("/")

PROMPT_SUFFIX = ", vertical 9:16 aspect ratio, cinematic lighting, ultra detailed, no text, no watermark"
# نموذج الصور: FLUX.1 schnell هو الأرخص في كتالوج Cloudflare (نحو 0.0006$ للصورة بـ4 خطوات)
# ويقع الاستعمال اليومي المعتاد (بضع صور) ضمن الحصة المجانية 10,000 neuron يومياً.
CF_MODEL = os.getenv("CF_MODEL", "@cf/black-forest-labs/flux-1-schnell").strip()
CF_STEPS = max(1, min(8, int(os.getenv("CF_STEPS", "4"))))      # 4 = الافتراضي للنموذج، 8 = الحد الأقصى
CF_API_BASE = os.getenv("CF_API_BASE", "https://api.cloudflare.com/client/v4").rstrip("/")

# --- مكتبة الصور الاحتياطية: كل صورة مشهد أول نجح توليدها تُحفظ هنا، وتُستعمل عند فشل Cloudflare ---
LIBRARY_DIR = ROOT / "library"
LIBRARY_MAX = int(os.getenv("LIBRARY_MAX", "150"))
LIBRARY_W, LIBRARY_H = 576, 1024    # الجزء 9:16 الذي يُستعمل فعلاً من صورة 1024×1024 (بلا فقد جودة)

MOCK_IMAGES = os.getenv("MOCK_IMAGES", "").strip() in ("1", "true", "yes")
NO_UPLOAD = os.getenv("NO_UPLOAD", "").strip() in ("1", "true", "yes")

EMPTY_MARKS = {"", "—", "–", "-", "--", "nan", "none", "null", "nat"}
AR_DIGITS = str.maketrans("٠١٢٣٤٥٦٧٨٩", "0123456789")


def log(msg=""):
    print(msg, flush=True)


def webhook_missing_msg():
    secret = "MAKE_WEBHOOK_URL_" + re.sub(r"[^A-Za-z0-9]", "_", TABLE).upper()
    return (f"رابط Make الخاص بالجدول «{TABLE}» غير مضبوط. أضف السر {secret} في GitHub "
            "(Settings → Secrets and variables → Actions). لا يوجد رابط بديل عام عمداً كي لا يُنشر "
            "محتوى جدول على سيناريو جدول آخر.")


def fail(msg):
    log(f"\n❌ {msg}")
    sys.exit(1)


# ----------------------------------------------------------------------------
# قراءة التقدم والجداول
# ----------------------------------------------------------------------------
def read_progress():
    if not PROGRESS_FILE.exists():
        return 0
    txt = PROGRESS_FILE.read_text(encoding="utf-8").strip()
    return int(txt) if txt else 0


def write_progress(value):
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    PROGRESS_FILE.write_text(str(value), encoding="utf-8")


def find_table(name):
    for ext in (".xlsx", ".csv"):
        p = TABLES_DIR / f"{name}{ext}"
        if p.exists():
            return p
    fail(f"لم أجد الجدول tables/{name}.xlsx أو tables/{name}.csv")


def load_table(name):
    path = find_table(name)
    if path.suffix.lower() == ".csv":
        last_err = None
        for enc in ("utf-8-sig", "utf-8", "cp1256"):
            try:
                return pd.read_csv(path, dtype=str, encoding=enc)
            except UnicodeDecodeError as e:
                last_err = e
        fail(f"تعذّر قراءة ترميز {path.name}: {last_err}")
    return pd.read_excel(path, dtype=str)


def norm_col(c):
    """يوحّد اسم العمود: بلا مسافات أو رموز، أرقام لاتينية، أحرف صغيرة."""
    return re.sub(r"[\W_]+", "", str(c)).translate(AR_DIGITS).lower()


def aliases(*names):
    return {norm_col(n) for n in names}


# أسماء الأعمدة المعتمدة (والأسماء البديلة المقبولة)
COL_ID = aliases("id", "الرقم", "الرقم (id)", "رقم")
COL_CAPTION = aliases("الوصف", "caption", "الوصف (caption)", "description", "captions")
COL_HOOK = aliases("المشهد 1", "scene 1")
COL_HOOK_PROMPT = aliases("برومبت 1", "برومبت المشهد 1", "prompt 1", "prompt")
COL_OUTRO = aliases("الختام", "مشهد الختام", "outro")
COL_OUTRO_KW = aliases("كلمات الختام", "كلمات مشهد الختام", "outro keywords")


def scene_cols(n):
    return (aliases(f"المشهد {n}", f"scene {n}"),
            aliases(f"كلمات {n}", f"كلمات المشهد {n}", f"keywords {n}", f"kw {n}"))


def find_col(df, wanted):
    for c in df.columns:
        if norm_col(c) in wanted:
            return c
    return None


def clean(v):
    if v is None:
        return ""
    try:
        if pd.isna(v):
            return ""
    except (TypeError, ValueError):
        pass
    s = str(v).replace("\u200f", "").replace("\u200e", "").strip()
    return "" if s.lower() in EMPTY_MARKS else s


def get_row(df, idx):
    """يحوّل صف الجدول الموحّد إلى: الوصف، رقم الفيديو، وقائمة المشاهد (عنوان + نقاط + ختام)."""
    def cell(wanted):
        c = find_col(df, wanted)
        return clean(df.iloc[idx][c]) if c is not None else ""

    hook = cell(COL_HOOK)
    if not hook:
        fail(f"عمود «المشهد 1» (العنوان) فارغ أو غير موجود في الصف {idx + 1}.")
    prompt = cell(COL_HOOK_PROMPT)
    if not prompt and not MOCK_IMAGES:
        fail(f"عمود «برومبت 1» فارغ أو غير موجود في الصف {idx + 1}.")
    scenes = [{"n": 1, "kind": "hook", "text": hook, "prompt": prompt}]
    for n in range(2, MAX_SCENES + 1):
        text_cols, kw_cols = scene_cols(n)
        text = cell(text_cols)
        if text:
            scenes.append({"n": n, "kind": "body", "text": text, "keywords": cell(kw_cols)})
    scenes.append({"n": "ختام", "kind": "outro", "text": cell(COL_OUTRO) or OUTRO_FALLBACK_TEXT,
                   "keywords": cell(COL_OUTRO_KW)})
    try:
        video_id = int(float(cell(COL_ID)))
    except ValueError:
        video_id = idx + 1
    return {"caption": cell(COL_CAPTION), "video_id": video_id, "scenes": scenes}


def write_last_music(name):
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    LAST_MUSIC_FILE.write_text(name, encoding="utf-8")


def read_used():
    if not HISTORY_FILE.exists():
        return set()
    return {ln.strip() for ln in HISTORY_FILE.read_text(encoding="utf-8").splitlines() if ln.strip()}


def append_used(keys):
    if not keys:
        return
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    with open(HISTORY_FILE, "a", encoding="utf-8") as f:
        for k in sorted(keys):
            f.write(k + "\n")


# ----------------------------------------------------------------------------
# توليد الصور
# ----------------------------------------------------------------------------
def mock_image(n, out_path):
    rnd = random.Random(n * 7919)
    img = Image.new("RGB", (1024, 1024))
    top = (rnd.randint(10, 90), rnd.randint(10, 90), rnd.randint(60, 160))
    bot = (rnd.randint(80, 200), rnd.randint(20, 90), rnd.randint(20, 90))
    px = img.load()
    for y in range(1024):
        t = y / 1023
        c = tuple(int(top[i] * (1 - t) + bot[i] * t) for i in range(3))
        for x in range(1024):
            px[x, y] = c
    d = ImageDraw.Draw(img)
    for _ in range(14):
        r = rnd.randint(40, 220)
        x, y = rnd.randint(0, 1024), rnd.randint(0, 1024)
        col = tuple(rnd.randint(60, 255) for _ in range(3))
        d.ellipse((x - r, y - r, x + r, y + r), outline=col, width=6)
    img.save(out_path, "PNG")


def generate_image(prompt, out_path):
    """يولّد صورة عبر Cloudflare ويحفظها في out_path. يرفع RuntimeError عند الفشل ليُستعمل البديل."""
    account = os.getenv("CF_ACCOUNT_ID", "").strip()
    token = os.getenv("CF_API_TOKEN", "").strip()
    if not account or not token:
        raise RuntimeError("المتغيران CF_ACCOUNT_ID و CF_API_TOKEN غير مضبوطين")
    url = f"{CF_API_BASE}/accounts/{account}/ai/run/{CF_MODEL}"
    max_base = 2048 - len(PROMPT_SUFFIX)
    full_prompt = prompt[:max_base] + PROMPT_SUFFIX
    headers = {"Authorization": f"Bearer {token}", "Content-Type": "application/json"}
    payload = {"prompt": full_prompt, "steps": CF_STEPS}

    last = ""
    for attempt in range(1, 4):
        try:
            r = requests.post(url, headers=headers, json=payload, timeout=180)
            if r.status_code == 200:
                data = r.json()
                b64 = (data.get("result") or {}).get("image") or data.get("image")
                if not b64:
                    raise RuntimeError(f"رد بدون صورة: {str(data)[:300]}")
                raw = base64.b64decode(b64)
                Image.open(io.BytesIO(raw)).verify()
                out_path.write_bytes(raw)
                return
            last = f"HTTP {r.status_code}: {r.text[:300]}"
            if r.status_code not in (429, 500, 502, 503, 504):
                break                                   # خطأ دائم (مفتاح خاطئ، طلب مرفوض...)
        except (requests.RequestException, RuntimeError, ValueError) as e:
            last = str(e)
        if attempt < 3:
            wait = 4 * attempt
            log(f"   ⚠️ محاولة {attempt} فشلت ({last[:120]}) — إعادة بعد {wait}ث")
            time.sleep(wait)
    raise RuntimeError(last)


def procedural_image(seed_text, out_path):
    """آخر ضمان: خلفية داكنة غامضة (تدرج + إضاءة ضبابية) تُولَّد محلياً بلا أي خدمة."""
    rnd = random.Random(seed_text)
    w = h = 1024
    top, bottom = rnd.choice([((14, 16, 44), (60, 24, 70)), ((8, 22, 40), (24, 70, 92)),
                              ((20, 12, 34), (88, 34, 50)), ((10, 14, 30), (30, 52, 90))])
    img = Image.composite(Image.new("RGB", (w, h), bottom), Image.new("RGB", (w, h), top),
                          Image.linear_gradient("L").resize((w, h)))
    glow = Image.new("RGB", (w, h), (0, 0, 0))
    gd = ImageDraw.Draw(glow)
    for _ in range(26):
        r = rnd.randint(30, 130)
        x, y = rnd.randint(0, w), rnd.randint(0, h)
        col = tuple(rnd.randint(60, 200) // 3 for _ in range(3))
        gd.ellipse((x - r, y - r, x + r, y + r), fill=col)
    img = ImageChops.add(img, glow.filter(ImageFilter.GaussianBlur(22)))
    img.save(out_path, "JPEG", quality=92)


def _prompt_words(text):
    return set(re.findall(r"[a-z]{3,}", (text or "").lower()))


def pick_library_image(prompt, rng):
    """يختار من المكتبة صورة قريبة من البرومبت (تقاطع الكلمات) عشوائياً بين أفضل 5."""
    files = sorted(LIBRARY_DIR.glob("*.jpg")) if LIBRARY_DIR.exists() else []
    if not files:
        return None
    want = _prompt_words(prompt)
    scored = []
    for f in files:
        side = f.with_suffix(".txt")
        have = _prompt_words(side.read_text(encoding="utf-8") if side.exists() else "")
        scored.append((len(want & have) / (len(want | have) or 1), f))
    scored.sort(key=lambda x: -x[0])
    return rng.choice([f for _, f in scored[:5]])


def trim_library():
    """يُبقي أحدث LIBRARY_MAX صورة (الاسم يبدأ بالتاريخ فالترتيب الأبجدي = الزمني)."""
    files = sorted(LIBRARY_DIR.glob("*.jpg"))
    for f in files[:max(0, len(files) - LIBRARY_MAX)]:
        f.unlink(missing_ok=True)
        f.with_suffix(".txt").unlink(missing_ok=True)


def save_to_library(img, prompt, video_id):
    LIBRARY_DIR.mkdir(parents=True, exist_ok=True)
    name = f"{datetime.now(timezone.utc):%Y%m%d-%H%M%S}-{TABLE}-{video_id}"
    cover_fit(img, LIBRARY_W, LIBRARY_H).save(LIBRARY_DIR / f"{name}.jpg", "JPEG", quality=88, optimize=True)
    (LIBRARY_DIR / f"{name}.txt").write_text((prompt or "")[:400], encoding="utf-8")
    trim_library()
    return name


def ai_image(prompt, n, out_path, rng):
    """يرجع مصدر الصورة: cloudflare | mock | library | procedural.
    عند فشل Cloudflare: صورة من الصور التي أنشأها المشروع سابقاً (library/)، وإلا خلفية مولّدة محلياً."""
    if MOCK_IMAGES:
        mock_image(n, out_path)
        return "mock"
    try:
        generate_image(prompt, out_path)
        return "cloudflare"
    except RuntimeError as e:
        log(f"   ⚠️ فشل توليد الصورة عبر Cloudflare ({str(e)[:160]})")
    pick = pick_library_image(prompt, rng)
    if pick:
        shutil.copy(pick, out_path)
        log(f"   ♻️  استُعملت صورة من مكتبة الصور السابقة: {pick.name}")
        return "library"
    procedural_image(prompt or str(n), out_path)
    log("   ♻️  لا توجد صور سابقة بعد — خلفية داكنة مولّدة محلياً")
    return "procedural"


def prepare_bg(img, out_path):
    bg = cover_fit(img, BG_W, BG_H).filter(ImageFilter.UnsharpMask(radius=2, percent=50, threshold=3))
    bg.save(out_path, "JPEG", quality=95)
    return out_path


def cover_fit(img, tw, th):
    scale = max(tw / img.width, th / img.height)
    nw, nh = math.ceil(img.width * scale), math.ceil(img.height * scale)
    img = img.resize((nw, nh), Image.LANCZOS)
    left, top = (nw - tw) // 2, (nh - th) // 2
    return img.crop((left, top, left + tw, top + th))


# ----------------------------------------------------------------------------
# طبقة النص
# ----------------------------------------------------------------------------
class FontBook:
    """يختار لكل كلمة أول خط (بترتيب اسم الملف في assets/fonts) يغطي كل أحرفها،
    فيعمل المشروع مع أي لغة تضيف لها خطاً: لاتينية، سيريلية، عربية، يونانية، وغيرها."""

    def __init__(self, paths):
        self.fonts = []
        for p in paths:
            try:
                cmap = TTFont(str(p), fontNumber=0, lazy=True).getBestCmap() or {}
            except Exception as e:                       # ملف تالف أو ليس خطاً
                log(f"   ⚠️ تعذّر قراءة الخط {Path(p).name}: {e}")
                continue
            self.fonts.append((Path(p), set(cmap)))
        if not self.fonts:
            fail("لا توجد خطوط صالحة داخل assets/fonts/.")
        self._cache, self._warned = {}, set()

    def path_for(self, text):
        need = {ord(c) for c in text if not c.isspace() and unicodedata.category(c) not in ("Cc", "Cf")}
        if not need:
            return self.fonts[0][0]
        best, best_missing = None, None
        for path, cmap in self.fonts:
            missing = need - cmap
            if not missing:
                return path
            if best is None or len(missing) < len(best_missing):
                best, best_missing = path, missing
        key = frozenset(best_missing)
        if key not in self._warned:
            self._warned.add(key)
            log("   ⚠️ أحرف غير موجودة في أي خط داخل assets/fonts: "
                + "".join(chr(c) for c in sorted(best_missing)) + " — أضف خطاً يدعمها")
        return best

    def font(self, text, size):
        path = self.path_for(text)
        if (path, size) not in self._cache:
            # BASIC ضروري: التشكيل والاتجاه يتمّان عبر arabic_reshaper + python-bidi،
            # ولو تُرك raqm لأعاد ترتيب الحروف مرة ثانية وانعكس النص العربي.
            scale = next((v for k, v in FONT_SCALES.items() if k in path.name.lower()), 1.0)
            self._cache[(path, size)] = ImageFont.truetype(
                str(path), max(8, round(size * scale)), layout_engine=ImageFont.Layout.BASIC)
        return self._cache[(path, size)]


_FONTS = None


def get_fonts():
    global _FONTS
    if _FONTS is None:
        paths = []
        if FONTS_DIR.exists():
            paths = sorted(p for p in FONTS_DIR.iterdir() if p.suffix.lower() in (".ttf", ".otf", ".ttc"))
        if LEGACY_FONT.exists():
            paths.append(LEGACY_FONT)
        if not paths:
            fail("لا توجد خطوط داخل assets/fonts/ (ضع خطوط .ttf أو .otf هناك).")
        _FONTS = FontBook(paths)
        log("   الخطوط: " + " ، ".join(p.name for p, _ in _FONTS.fonts))
    return _FONTS


def is_rtl_char(ch):
    return unicodedata.bidirectional(ch) in ("R", "AL")


def has_rtl(s):
    return any(is_rtl_char(c) for c in s)


def paragraph_is_rtl(text):
    """اتجاه الفقرة من أول حرف قوي: عربي/عبري ← من اليمين لليسار، وإلا من اليسار لليمين."""
    for ch in text:
        b = unicodedata.bidirectional(ch)
        if b in ("R", "AL"):
            return True
        if b == "L":
            return False
    return False


def shape(text):
    """العربية تحتاج ربط الحروف وإعادة ترتيب بصري؛ غيرها يُرسم كما هو."""
    return get_display(arabic_reshaper.reshape(text), base_dir="R") if has_rtl(text) else text


EMOJI_RE = re.compile("[\U00010000-\U0010FFFF\u2600-\u27BF\u2B00-\u2BFF\uFE0F\u200d]")
PUNCT = "،,.…!؟?:؛;\"'«»()¿¡“”‘’—–-"


def strip_emoji(text):
    """الإيموجي لا يوجد في الخط العربي فيظهر مربعاً، لذلك يُحذف من النص المرسوم."""
    text = EMOJI_RE.sub("", text)
    return "\n".join(re.sub(r"[ \t\r]+", " ", ln).strip() for ln in text.split("\n")).strip()


def pick_highlight_words(words, rng, min_len=3):
    """يختار موضع كلمة عشوائية للتمييز، متجنباً الكلمات القصيرة جداً (في، من، une، les...)."""
    good = [i for i, w in enumerate(words) if len(w.strip(PUNCT)) >= min_len]
    pool = good or list(range(len(words)))
    return rng.choice(pool) if pool else None


def make_tokens(text, kind, hl_color=None, hl_index=None, rtl=True):
    """يقسّم النص إلى وحدات ملوّنة: hook كله ذهبي؛ وفي body/outro تُميَّز كلمة واحدة
    (hl_index) أو الكلمات التي قبل النقطتين (HIGHLIGHT_MODE=colon) بلون hl_color."""
    if kind == "hook":
        words = text.split()
        colors = [GOLD] * len(words)
    elif HIGHLIGHT_MODE == "colon":
        m = re.search(r"[:：]", text)
        if m:
            before = text[:m.end()].split()
            words = before + text[m.end():].split()
            colors = [hl_color if i < len(before) else None for i in range(len(words))]
        else:
            log(f"   ⚠️ لا توجد نقطتان (:) في النص «{text[:30]}…» — لن تُلوَّن أي كلمة")
            words = text.split()
            colors = [None] * len(words)
    else:
        words = text.split()
        colors = [hl_color if i == hl_index else None for i in range(len(words))]

    tokens = []
    for w, color in zip(words, colors):
        if (rtl and tokens and not has_rtl(w) and not has_rtl(tokens[-1]["text"])
                and tokens[-1]["color"] == color):
            tokens[-1]["text"] += " " + w      # داخل نص عربي: الكلمات اللاتينية المتتالية وحدة واحدة
        else:
            tokens.append({"text": w, "color": color})
    return tokens


def split_overwide(tokens, max_w, fonts, size):
    """كلمة أعرض من عرض النص (مثل الكلمات الألمانية المركّبة الطويلة): تُقسَّم بشرطة كحل أخير."""
    out = []
    for t in tokens:
        if t["w"] <= max_w:
            out.append(t)
            continue
        chunks, cur = [], ""
        for ch in t["text"]:
            trial = cur + ch + "-"
            if cur and fonts.font(trial, size).getlength(trial) > max_w:
                chunks.append(cur + "-")
                cur = ch
            else:
                cur += ch
        chunks.append(cur)
        # توزيع متوازن: نفس عدد القطع لكن بأطوال متقاربة (بدل ترك حرف وحيد في الآخر)
        k, text = len(chunks), t["text"]
        step = -(-len(text) // k)
        even = [text[i * step:(i + 1) * step] for i in range(k)]
        even = [c + "-" for c in even[:-1]] + even[-1:]
        if all(fonts.font(c, size).getlength(c) <= max_w for c in even):
            chunks = even
        for c in chunks:
            font = fonts.font(c, size)
            out.append({**t, "text": c, "disp": c, "font": font, "w": font.getlength(c)})
    return out


def wrap_tokens(tokens, space, max_w):
    lines, cur, cur_w = [], [], 0.0
    for t in tokens:
        add = t["w"] if not cur else space + t["w"]
        if cur and cur_w + add > max_w:
            lines.append(cur)
            cur, cur_w = [t], t["w"]
        else:
            cur.append(t)
            cur_w += add
    if cur:
        lines.append(cur)
    return lines


def smoothstep(t):
    t = max(0.0, min(1.0, t))
    return t * t * (3 - 2 * t)


def make_card_panel(w, h, card):
    """لوحة لامعة بلون البطاقة (تدرج + لمعة زجاجية في النصف العلوي + حد فاتح)."""
    top, bottom = card["top"], card["bottom"]
    panel = Image.new("RGBA", (w, h))
    d = ImageDraw.Draw(panel)
    for yy in range(h):
        t = yy / max(1, h - 1)
        d.line([(0, yy), (w, yy)],
               fill=tuple(int(top[i] * (1 - t) + bottom[i] * t) for i in range(3)) + (255,))
    gloss = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    gd = ImageDraw.Draw(gloss)
    gh = int(h * 0.50)
    for yy in range(gh):
        a = int(125 * (1 - yy / gh) ** 1.4 + 6)
        gd.line([(0, yy), (w, yy)], fill=(255, 255, 255, a))
    inset = Image.new("L", (w, h), 0)
    ImageDraw.Draw(inset).rounded_rectangle((7, 7, w - 8, h - 8),
                                            radius=OUTRO_RADIUS - 5, fill=255)
    gloss.putalpha(ImageChops.multiply(gloss.getchannel("A"), inset))
    panel = Image.alpha_composite(panel, gloss)
    ImageDraw.Draw(panel).rounded_rectangle((1, 1, w - 2, h - 2), radius=OUTRO_RADIUS,
                                            outline=card["border"] + (235,), width=4)
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, w - 1, h - 1), radius=OUTRO_RADIUS, fill=255)
    panel.putalpha(mask)
    return panel


def video_style(video_id):
    """لون التمييز ولون بطاقة الختام لهذا الفيديو؛ يتغيران في كل فيديو ولا يتكرران في متتاليين."""
    hl_name, hl_rgb = HIGHLIGHTS[video_id % len(HIGHLIGHTS)]
    card = CARDS[(video_id * 3 + 1) % len(CARDS)]
    return {"hl_name": hl_name, "hl": hl_rgb, "card": card}


def outro_highlight(style):
    """لون التمييز داخل بطاقة الختام: لون الفيديو، أو بديل مقروء إن تقارب مع لون البطاقة."""
    if style["hl_name"] not in style["card"]["clash"]:
        return style["hl"]
    for name, rgb in HIGHLIGHTS:
        if name in ("yellow", "cyan") and name not in style["card"]["clash"]:
            return rgb
    return WHITE


def pick_text_fx(count, rng):
    """حركة نص عشوائية لكل مشهد دون تكرار الحركة نفسها في مشهدين متتاليين."""
    out = []
    for _ in range(count):
        out.append(rng.choice([f for f in TEXT_FX if not out or f != out[-1]]))
    return out


def text_fx(effect, d_nom, fo):
    """يرجع (فلتر تكبير اختياري، تعبير x، تعبير y) لحركة النص داخل overlay.
    الدخول يتباطأ تدريجياً (ease-out) والخروج يتسارع."""
    tout = max(0.0, d_nom - fo)
    ein = f"pow(1-min(t/{TEXT_IN_DUR},1),3)"                  # 1 ← 0 عند الدخول
    xout = f"pow(min(max((t-{tout:.3f})/{fo},0),1),2)"        # 0 ← 1 عند الخروج
    scale, ox, oy = "", "0", "0"
    if effect == "rise":
        oy = f"{FX_SLIDE_IN}*{ein}-{FX_SLIDE_OUT}*{xout}"
    elif effect == "fall":
        oy = f"-{FX_SLIDE_IN}*{ein}+{FX_SLIDE_OUT}*{xout}"
    elif effect == "slide_left":
        ox = f"{FX_SIDE_IN}*{ein}-{FX_SIDE_OUT}*{xout}"
    elif effect == "slide_right":
        ox = f"-{FX_SIDE_IN}*{ein}+{FX_SIDE_OUT}*{xout}"
    elif effect == "zoom":
        sc = f"(1-{FX_ZOOM_IN}*{ein}+{FX_ZOOM_OUT}*{xout})"
        scale = f"scale=w='iw*{sc}':h='ih*{sc}':eval=frame,"
        ox, oy = "(W-w)/2", "(H-h)/2"
    return scale, ox, oy


def build_text_layer(text, kind, bg_path, fg_path, rng, style):
    """يبني طبقتين شفافتين مستقلتين: خلفية ثابتة (تدرج أسود أو بطاقة الختام) إلى bg_path،
    والنص نفسه (مع ظله وشريط العنوان) إلى fg_path ليتحرك ويظهر ويختفي بحركة مستقلة.
    kind: hook (المشهد الأول) | body (2+) | outro (الختام)."""
    text = strip_emoji(text)
    size = {"hook": HOOK_FONT_SIZE, "outro": OUTRO_FONT_SIZE}.get(kind, BODY_FONT_SIZE)
    max_w = OUTRO_TEXT_W if kind == "outro" else MAX_TEXT_W
    hl_color = outro_highlight(style) if kind == "outro" else style["hl"]
    paragraphs = text.split("\n") if kind == "outro" else [text]
    fonts = get_fonts()

    # موضع الكلمة المميّزة (عشوائي لكن ثابت عبر محاولات تصغير الخط)
    hl_pos = None
    if kind != "hook" and HIGHLIGHT_MODE != "colon":
        flat = [(pi, wi) for pi, para in enumerate(paragraphs) for wi, _ in enumerate(para.split())]
        words_flat = [w for para in paragraphs for w in para.split()]
        if flat:
            hl_pos = flat[pick_highlight_words(words_flat, rng, 3 if paragraph_is_rtl(text) else 4)]

    floor = max(MIN_FONT_SIZE, int(size * 0.8))     # أقل حجم نقبله لإبقاء كلمة طويلة سليمة
    while True:
        space = max(fonts.font("a", size).getlength(" "), size * 0.25)
        lines = []                                  # عناصرها: (وحدات السطر، هل الاتجاه RTL)
        overwide = False
        for pi, para in enumerate(paragraphs):
            rtl = paragraph_is_rtl(para)
            idx = hl_pos[1] if hl_pos and hl_pos[0] == pi else None
            toks = make_tokens(para, kind, hl_color, idx, rtl)
            for t in toks:
                t["disp"] = shape(t["text"])
                t["font"] = fonts.font(t["disp"], size)
                t["w"] = t["font"].getlength(t["disp"])
            if any(t["w"] > max_w for t in toks):
                if size > floor:
                    overwide = True                 # نصغّر الخط قليلاً أولاً
                elif not rtl:
                    toks = split_overwide(toks, max_w, fonts, size)
            lines += [(ln, rtl) for ln in wrap_tokens(toks, space, max_w)]
        if overwide:
            size -= 4
            continue
        line_h = int(size * LINE_SPACING)
        block_h = line_h * len(lines)
        if block_h <= MAX_BLOCK_H or size <= MIN_FONT_SIZE:
            break
        size -= 4
    widest = max(sum(t["w"] for t in ln) + space * (len(ln) - 1) for ln, _ in lines)

    bar_extra = (BAR_GAP + BAR_HEIGHT) if kind == "hook" else 0
    full_h = block_h + bar_extra
    top = int(H * TEXT_CENTER_Y - full_h / 2)

    # ---- طبقة الخلفية (ثابتة) ----
    layer = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    if kind == "outro":
        card = style["card"]
        panel_w = int(min(W - 2 * PANEL_MARGIN, max(520, widest + 2 * OUTRO_PAD_X)))
        panel_h = int(block_h + 2 * OUTRO_PAD_Y - size * 0.3)
        px0, py0 = (W - panel_w) // 2, top - OUTRO_PAD_Y + int(size * 0.05)
        glow_src = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        ImageDraw.Draw(glow_src).rounded_rectangle(
            (px0, py0, px0 + panel_w, py0 + panel_h), radius=OUTRO_RADIUS, fill=card["glow"] + (255,))
        glow = glow_src.filter(ImageFilter.GaussianBlur(34))
        layer = Image.alpha_composite(layer, glow)
        layer = Image.alpha_composite(layer, glow)
        panel_full = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        panel_full.paste(make_card_panel(panel_w, panel_h, card), (px0, py0))
        layer = Image.alpha_composite(layer, panel_full)
    else:
        y0, y1 = max(0, top - GRAD_PAD), min(H - 1, top + full_h + GRAD_PAD)
        ramp = max(1.0, min(GRAD_RAMP, (y1 - y0) / 2))
        col = [0] * H
        for y in range(y0, y1 + 1):
            t = min((y - y0) / ramp, (y1 - y) / ramp, 1.0)
            col[y] = int(255 * GRAD_ALPHA * smoothstep(t))
        ga = Image.new("L", (1, H))
        ga.putdata(col)
        ga = ga.resize((W, H))
        grad = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        grad.putalpha(ga)
        layer = Image.alpha_composite(layer, grad)
    layer.save(bg_path, "PNG")

    # ---- طبقة النص (متحركة) ----
    shadow_mask = Image.new("L", (W, H), 0)
    sd = ImageDraw.Draw(shadow_mask)
    text_layer = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    td = ImageDraw.Draw(text_layer)

    y = top
    for line, rtl in lines:
        lw = sum(t["w"] for t in line) + space * (len(line) - 1)
        base = y + int(size * BASELINE_FRAC)       # خط الأساس: يوحّد المحاذاة بين الخطوط المختلفة
        x = (W + lw) / 2 if rtl else (W - lw) / 2  # RTL: نبدأ من الحافة اليمنى
        for t in line:
            if rtl:
                x -= t["w"]
            color = t["color"] or WHITE
            sd.text((x + SHADOW_DX, base + SHADOW_DY), t["disp"], font=t["font"], fill=255, anchor="ls")
            td.text((x, base), t["disp"], font=t["font"], fill=color + (255,),
                    stroke_width=STROKE, stroke_fill=(0, 0, 0, 255), anchor="ls")
            x = x - space if rtl else x + t["w"] + space
        y += line_h

    shadow_mask = shadow_mask.filter(ImageFilter.GaussianBlur(SHADOW_BLUR))
    shadow_mask = shadow_mask.point(lambda v: int(v * 0.9))
    shadow = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    shadow.putalpha(shadow_mask)
    fg = shadow

    if kind == "hook":
        bar_w = int(max(320, min(620, widest * 0.6)))
        bx0, bx1 = (W - bar_w) // 2, (W + bar_w) // 2
        by0 = top + block_h + BAR_GAP
        by1 = by0 + BAR_HEIGHT
        glow_src = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        ImageDraw.Draw(glow_src).rounded_rectangle(
            (bx0, by0, bx1, by1), radius=BAR_HEIGHT // 2, fill=BAR_COLOR + (255,))
        glow = glow_src.filter(ImageFilter.GaussianBlur(BAR_GLOW_BLUR))
        fg = Image.alpha_composite(fg, glow)
        fg = Image.alpha_composite(fg, glow)              # مرتان لتقوية التوهج
        fg = Image.alpha_composite(fg, glow_src)
        core = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        ImageDraw.Draw(core).rounded_rectangle(
            (bx0 + 6, by0 + 3, bx1 - 6, by0 + 6), radius=2, fill=BAR_CORE + (200,))
        fg = Image.alpha_composite(fg, core)

    fg = Image.alpha_composite(fg, text_layer)
    fg.save(fg_path, "PNG")


# ----------------------------------------------------------------------------
# FFmpeg
# ----------------------------------------------------------------------------
def run(cmd):
    cmd = [str(c) for c in cmd]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if p.returncode != 0:
        log("---- أمر FFmpeg الفاشل ----")
        log(" ".join(cmd))
        log("---- stderr ----")
        log(p.stderr[-3000:])
        fail("فشل تنفيذ FFmpeg.")
    return p


def scene_frames(k, text, kind="body"):
    if kind == "outro":
        d = min(OUTRO_MAX_DURATION, max(OUTRO_MIN_DURATION, len(text.split()) * WORD_SEC + BASE_SEC))
    elif k == 0:
        d = HOOK_DURATION
    else:
        d = min(MAX_SCENE, max(MIN_SCENE, len(text.split()) * WORD_SEC + BASE_SEC))
    return int(round(d * FPS))


def ken_burns(motion, n, per_frame=False):
    (z0, x0, y0), (z1, x1, y1) = motion
    den = max(1, n - 1)                       # آخر إطار = نقطة النهاية بالضبط
    p = f"on/{den}"
    z = f"{z0:.4f}+({z1:.4f}-{z0:.4f})*{p}"
    fx = f"({x0:.4f}+({x1:.4f}-{x0:.4f})*{p})"
    fy = f"({y0:.4f}+({y1:.4f}-{y0:.4f})*{p})"
    d = 1 if per_frame else n                 # مقطع فيديو: إطار واحد لكل إطار داخل
    return (f"zoompan=z='{z}':x='(iw-iw/zoom)*{fx}':y='(ih-ih/zoom)*{fy}'"
            f":d={d}:s={W}x{H}:fps={FPS}")


def pick_motions(count, rng):
    """حركات عشوائية دون تكرار أي من آخر حركتين (فلا يظهر نمط مثل أ-ب-أ)."""
    names = []
    for _ in range(count):
        choice = rng.choice([m for m in MOTIONS if m not in names[-2:]])
        names.append(choice)
    return names


def pick_transitions(count, rng):
    """انتقالات عشوائية دون تكرار أي من آخر انتقالين."""
    out = []
    for _ in range(count):
        recent = [t[0] for t in out[-2:]]
        out.append(rng.choice([t for t in TRANSITION_POOL if t[0] not in recent]))
    return out


def render_scene(motion, src, txt_bg, txt_fg, fx, frames, out_path, loop_frame=None, nominal=None):
    """src: {"kind": "image", "path"} أو {"kind": "video", "path", "start"}.
    loop_frame: أول إطار من الفيديو؛ يُذاب فيه آخر مشهد ليتطابق الإطار الأخير مع الأول."""
    d = frames / FPS                              # الطول الفعلي (قد يتضمن ذيلاً للانتقال)
    d_nom = (nominal or frames) / FPS             # المدة الأصلية للمشهد
    fo = LOOP_BLEND if loop_frame else FADE_OUT
    cmd = ["ffmpeg", "-y", "-hide_banner", "-loglevel", "error"]
    if src["kind"] == "video":
        need = d * CLIP_SPEED + 0.4               # ثوانٍ من المقطع الأصلي (قبل التسريع)
        cmd += ["-ss", f"{src['start']:.3f}", "-t", f"{need:.3f}", "-i", src["path"]]
        bg = (f"[0:v]setpts=(PTS-STARTPTS)/{CLIP_SPEED},fps={FPS},"
              # قصّ 9:16 من منتصف الفيديو الأفقي (أو العمودي) ثم تكبير لدقة العمل
              "crop=w='if(gt(iw/ih,9/16),ih*9/16,iw)':h='if(gt(iw/ih,9/16),ih,iw*16/9)',"
              f"scale={VBG_W}:{VBG_H}:flags=bicubic,setsar=1,"
              f"{ken_burns(motion, frames, per_frame=True)},")
    else:
        cmd += ["-i", src["path"]]
        bg = f"[0:v]{ken_burns(motion, frames)},"
    fx_scale, fx_x, fx_y = text_fx(fx, d_nom, fo)
    fg = (
        f"{bg}{GRADE},vignette=angle=PI/4,format=yuv420p[bg];"
        # الخلفية الثابتة للنص: ظهور واختفاء بالتلاشي فقط
        f"[1:v]format=rgba,fade=t=in:st=0:d={FADE_IN}:alpha=1,"
        f"fade=t=out:st={d_nom - fo:.3f}:d={fo}:alpha=1[tbg];"
        # النص: تلاشي + حركة دخول وخروج (صعود/سقوط/انزلاق/تكبير)
        f"[2:v]format=rgba,fade=t=in:st=0:d={TEXT_FADE_IN}:alpha=1,"
        f"fade=t=out:st={d_nom - fo:.3f}:d={fo}:alpha=1,{fx_scale}format=rgba[tfg];"
        "[bg][tbg]overlay=0:0:shortest=1:format=auto[v1];"
        f"[v1][tfg]overlay=x='{fx_x}':y='{fx_y}':shortest=1:format=auto[v0];"
    )
    cmd += ["-loop", "1", "-framerate", FPS, "-t", f"{d:.3f}", "-i", txt_bg,
            "-loop", "1", "-framerate", FPS, "-t", f"{d:.3f}", "-i", txt_fg]
    if loop_frame:
        cmd += ["-loop", "1", "-framerate", FPS, "-t", f"{d:.3f}", "-i", loop_frame]
        st = max(0.0, d - LOOP_BLEND - 1 / FPS)
        fg += (
            f"[3:v]format=rgba,fade=t=in:st={st:.3f}:d={LOOP_BLEND}:alpha=1[lp];"
            "[v0][lp]overlay=0:0:shortest=1:format=auto,format=yuv420p[v]"
        )
    else:
        fg += "[v0]format=yuv420p[v]"
    run(cmd + ["-filter_complex", fg,
               "-map", "[v]", "-frames:v", frames, "-r", FPS,
               "-c:v", "libx264", "-preset", "medium", "-crf", "16",
               "-pix_fmt", "yuv420p", "-an", out_path])


def join_clips(clips, frames_list, trans, out_path):
    """يضم المشاهد بانتقالات xfade متنوعة. كل مقطع (عدا الأخير) أطول بمقدار مدة الانتقال
    التالي، فتبقى لحظات بداية المشاهد والمدة الكلية كما هي تماماً."""
    cmd = ["ffmpeg", "-y", "-hide_banner", "-loglevel", "error"]
    for c in clips:
        cmd += ["-i", c]
    if len(clips) == 1:
        run(cmd + ["-c", "copy", out_path])
        return
    parts, prev, start = [], "[0:v]", 0.0
    for i in range(1, len(clips)):
        start += frames_list[i - 1] / FPS
        name, dur = trans[i - 1]
        label = f"[x{i}]" if i < len(clips) - 1 else "[vout]"
        parts.append(f"{prev}[{i}:v]xfade=transition={name}:duration={dur}:"
                     f"offset={start:.4f}{label}")
        prev = label
    run(cmd + ["-filter_complex", ";".join(parts), "-map", prev, "-r", FPS,
               "-c:v", "libx264", "-preset", "medium", "-crf", "16",
               "-pix_fmt", "yuv420p", "-an", out_path])


def pick_files(folder, exts):
    if not folder.exists():
        return []
    return sorted(p for p in folder.iterdir() if p.is_file() and p.suffix.lower() in exts)


def audio_duration(path):
    p = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=duration",
                        "-of", "csv=p=0", str(path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        return float(p.stdout.strip())
    except ValueError:
        return 0.0


def compose_final(base, total, dust, music, sfx, boundaries, out_path, music_start=0.0):
    """يدمج: الغبار + الموسيقى (من نقطة بداية عشوائية) + المؤثرات."""
    cmd = ["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", base]
    n_in = 1

    vparts = []
    if dust:
        cmd += ["-stream_loop", "-1", "-t", f"{total:.3f}", "-i", dust]
        d_idx = n_in
        n_in += 1
        vparts.append("[0:v]format=gbrp[b]")
        vparts.append(f"[{d_idx}:v]fps={FPS},scale={W}:{H}:force_original_aspect_ratio=increase,"
                      f"crop={W}:{H},setsar=1,format=gbrp[d]")
        vparts.append(f"[b][d]blend=all_mode={DUST_BLEND_MODE}:all_opacity={DUST_OPACITY}:shortest=1,"
                      f"format=yuv420p[vout]")
    else:
        vparts.append("[0:v]format=yuv420p[vout]")

    if music_start > 0:
        cmd += ["-ss", f"{music_start:.3f}"]
    cmd += ["-stream_loop", "-1", "-t", f"{total:.3f}", "-i", music]
    m_idx = n_in
    n_in += 1

    stereo = "aformat=sample_rates=44100:channel_layouts=stereo"
    aparts = [
        f"[{m_idx}:a]{stereo},atrim=0:{total:.3f},asetpts=PTS-STARTPTS,"
        f"volume={MUSIC_VOLUME},afade=t=in:st=0:d={MUSIC_FADE_IN},"
        f"afade=t=out:st={max(0.0, total - MUSIC_FADE_OUT):.3f}:d={MUSIC_FADE_OUT}[music]"
    ]

    k = len(boundaries)
    if sfx and k > 0:
        cmd += ["-i", sfx]
        s_idx = n_in
        n_in += 1
        aparts.append(f"[{s_idx}:a]{stereo},atrim=0:{SFX_MAX_LEN},asetpts=PTS-STARTPTS[sfxsrc]")
        if k > 1:
            aparts.append(f"[sfxsrc]asplit={k}" + "".join(f"[s{j}]" for j in range(k)))
        else:
            aparts.append("[sfxsrc]anull[s0]")
        for j, t in enumerate(boundaries):
            ms = max(0, int(round(t * 1000)) + SFX_OFFSET_MS)
            aparts.append(f"[s{j}]adelay={ms}|{ms}[e{j}]")
        # قاعدة صامتة بطول الفيديو كله: تضمن أن مسار المؤثرات يغطي المدة بالكامل
        # ولا ينتهي عند آخر مؤثر.
        aparts.append(f"anullsrc=r=44100:cl=stereo:d={total:.3f}[sil]")
        aparts.append("[sil]" + "".join(f"[e{j}]" for j in range(k)) +
                      f"amix=inputs={k + 1}:duration=longest:normalize=0,"
                      f"atrim=0:{total:.3f}[sfxfull]")
        # الموسيقى بمستوى ثابت (بلا خفض عند المؤثر) والمؤثر يُضاف فوقها بمستوى منخفض جداً
        aparts.append(f"[sfxfull]volume={SFX_VOLUME}[sfxmix]")
        aparts.append("[music][sfxmix]amix=inputs=2:duration=first:normalize=0,"
                      "alimiter=limit=0.95[aout]")
    else:
        aparts.append("[music]alimiter=limit=0.95[aout]")

    cmd += ["-filter_complex", ";".join(vparts + aparts),
            "-map", "[vout]", "-map", "[aout]",
            "-c:v", "libx264", "-preset", "medium", "-crf", "18",
            "-profile:v", "high", "-pix_fmt", "yuv420p", "-r", FPS,
            "-c:a", "aac", "-b:a", f"{AUDIO_KBPS}k", "-ar", "44100",
            "-t", f"{total:.3f}", "-movflags", "+faststart", out_path]
    run(cmd)


def encode_two_pass(src, dst, v_kbps, scale=None):
    passlog = WORK_DIR / "x264_2pass"
    vf = ["-vf", f"scale={scale[0]}:{scale[1]}:flags=lanczos"] if scale else []
    common = [*vf, "-c:v", "libx264", "-preset", "slow", "-x264-params", "aq-mode=3",
              "-b:v", f"{v_kbps}k",
              "-maxrate", f"{int(v_kbps * 1.4)}k", "-bufsize", f"{int(v_kbps * 2)}k",
              "-pix_fmt", "yuv420p", "-r", FPS, "-passlogfile", passlog]
    run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", src, *common,
         "-pass", "1", "-an", "-f", "null", os.devnull])
    run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", src, *common,
         "-pass", "2", "-c:a", "aac", "-b:a", f"{UPLOAD_AUDIO_KBPS}k", "-ar", "44100",
         "-movflags", "+faststart", dst])


def fit_to_payload(master, total, cover_path, out_path, limit_mb, copies, overhead, safety):
    """يضبط حجم الفيديو تحت السقف limit_mb: إن كان أكبر يُعاد ترميزه (2-pass) بحجم مناسب،
    وإن لم يكفِ معدل البت بدقة 1080 يُحوَّل إلى 720×1280 للحفاظ على وضوح الصورة.
    وضع file: السقف هو حد Webhook في Make (5MB). وضع link: سقف أعلى (LINK_MAX_MB)."""
    limit = int(limit_mb * 1024 * 1024)
    cover_bytes = cover_path.stat().st_size
    available = int(limit * safety) - copies * cover_bytes - overhead
    size = master.stat().st_size
    log(f"   حجم الفيديو الأصلي: {size / 1e6:.2f}MB | المتاح للفيديو: {available / 1e6:.2f}MB")
    if size <= available:
        shutil.copy(master, out_path)
        log(f"   يناسب الحد كما هو — الدقة {W}×{H} بلا ضغط إضافي")
        return
    v_kbps = int((available * 8 / total / 1000) * 0.96 - UPLOAD_AUDIO_KBPS)
    scale = None
    if v_kbps < MIN_KBPS_1080:
        scale = (LOW_W, LOW_H)
        log(f"   معدل البت الممكن بدقة {W}×{H} هو {v_kbps}kbps فقط (<{int(MIN_KBPS_1080)}) "
            f"← التحويل إلى {LOW_W}×{LOW_H} لصورة أوضح")
    if v_kbps < 600:
        log(f"   ⚠️ الفيديو طويل جداً لحد {limit_mb:g}MB (البت ريت {v_kbps}k) — سيُرفع إلى 600k")
        v_kbps = 600
    for attempt in range(1, 4):
        log(f"   إعادة ترميز (محاولة {attempt}): {v_kbps}kbps"
            f"{' @ ' + str(LOW_W) + '×' + str(LOW_H) if scale else ''}")
        encode_two_pass(master, out_path, v_kbps, scale)
        size = out_path.stat().st_size
        log(f"   الحجم الناتج: {size / 1e6:.2f}MB")
        if size <= available:
            return
        v_kbps = max(300, int(v_kbps * available / size * 0.94))
    log("   ⚠️ تعذّر النزول تحت الحد المطلوب؛ سنحاول الإرسال على أي حال.")


def fit_for_link(master, total, cover_path, out_path):
    """وضع الرابط: يُضغط الفيديو دائماً بدقة 1080×1920 (بلا تصغير).
    الهدف LINK_TARGET_MB (3MB)، لكن إن كان ذلك يُنزل جودة الصورة تحت MIN_VIDEO_KBPS
    يُسمح بحجم أكبر حتى السقف الصارم LINK_MAX_MB (5MB) الذي لا يُتجاوز أبداً."""
    cover_bytes = cover_path.stat().st_size       # الغلاف المدموج يدخل في حجم الملف
    target = int(LINK_TARGET_MB * 1_000_000 * 0.97) - cover_bytes
    cap = int(LINK_MAX_MB * 1_000_000 * 0.97) - cover_bytes
    size = master.stat().st_size

    def kbps(budget):
        return int((budget * 8 / total / 1000) * 0.96 - UPLOAD_AUDIO_KBPS)

    v_target, v_cap = kbps(target), kbps(cap)
    v_kbps = int(min(max(v_target, MIN_VIDEO_KBPS), v_cap))
    log(f"   الأصلي {size / 1e6:.1f}MB | معدل البت لـ {LINK_TARGET_MB:g}MB: {v_target}kbps"
        f" | السقف {LINK_MAX_MB:g}MB: {v_cap}kbps | المختار: {v_kbps}kbps")
    if v_kbps < MIN_VIDEO_KBPS:
        log(f"   ⚠️ الفيديو طويل: لا يتسع {LINK_MAX_MB:g}MB بمعدل {int(MIN_VIDEO_KBPS)}kbps "
            f"— الأولوية للسقف الصارم ({v_kbps}kbps)")
    for attempt in range(1, 4):
        log(f"   ضغط الفيديو (محاولة {attempt}): {v_kbps}kbps @ {W}×{H}")
        encode_two_pass(master, out_path, v_kbps)
        out_size = out_path.stat().st_size
        log(f"   الحجم الناتج: {out_size / 1e6:.2f}MB")
        if out_size <= cap:
            return
        v_kbps = max(300, int(v_kbps * cap / out_size * 0.94))
    log("   ⚠️ تعذّر النزول تحت السقف؛ سنحاول المتابعة على أي حال.")


def attach_cover(video, cover, out_path):
    run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
         "-i", video, "-i", cover,
         "-map", "0", "-map", "1", "-c", "copy",
         "-disposition:v:1", "attached_pic",
         "-movflags", "+faststart", out_path])


# ----------------------------------------------------------------------------
# الإرسال إلى Make.com
# ----------------------------------------------------------------------------
def send_to_make(video_path, cover_path, caption, video_id):
    url = os.getenv("MAKE_WEBHOOK_URL", "").strip()
    if not url:
        fail(webhook_missing_msg())
    total = video_path.stat().st_size + (cover_path.stat().st_size if SEND_COVER else 0)
    log(f"   حجم الإرسال التقريبي: {total / 1e6:.2f}MB (الغلاف مدموج داخل الفيديو"
        f"{' + مرسل منفصلاً' if SEND_COVER else ''})")

    last = ""
    for attempt in range(1, 4):
        try:
            with open(video_path, "rb") as fv, open(cover_path, "rb") as fc:
                files = {"video": (f"reel_{video_id}.mp4", fv, "video/mp4")}
                if SEND_COVER:
                    files["cover"] = (f"cover_{video_id}.jpg", fc, "image/jpeg")
                data = {"caption": caption, "video_id": str(video_id), "table": TABLE}
                r = requests.post(url, files=files, data=data, timeout=300)
            if 200 <= r.status_code < 300:
                log(f"   ✅ Make.com ردّ: {r.status_code} {r.text[:80]!r}")
                return
            last = f"HTTP {r.status_code}: {r.text[:300]}"
            if r.status_code == 413:
                last += " (الحمولة أكبر من حد Make.com)"
            if r.status_code < 500 and r.status_code != 429:
                break
        except requests.RequestException as e:
            last = str(e)
        log(f"   ⚠️ محاولة إرسال {attempt} فشلت ({last[:150]})")
        time.sleep(8 * attempt)
    fail(f"فشل الإرسال إلى Make.com: {last}")


# ----------------------------------------------------------------------------
# GitHub Releases: استضافة الفيديو مؤقتاً (24 ساعة) وإرسال رابطه إلى Make
# ----------------------------------------------------------------------------
def gh_settings():
    repo = (os.getenv("RELEASES_REPO") or os.getenv("GITHUB_REPOSITORY") or "").strip()
    token = (os.getenv("RELEASES_TOKEN") or os.getenv("GITHUB_TOKEN") or "").strip()
    if not repo or not token:
        fail("وضع الرابط يحتاج GITHUB_TOKEN و GITHUB_REPOSITORY (يوفّرهما GitHub Actions)، "
             "أو RELEASES_REPO و RELEASES_TOKEN إن استخدمت مستودعاً منفصلاً للفيديوهات.")
    headers = {"Authorization": f"Bearer {token}",
               "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28"}
    return repo, headers


def ensure_public_repo(repo, headers):
    r = requests.get(f"{GITHUB_API}/repos/{repo}", headers=headers, timeout=30)
    if r.status_code != 200:
        fail(f"تعذّر الوصول إلى المستودع {repo}: HTTP {r.status_code} {r.text[:150]}")
    if r.json().get("private"):
        fail(f"المستودع {repo} خاص (private)، فلن يستطيع Make أو فيسبوك فتح رابط الفيديو. "
             "اجعله عاماً، أو أنشئ مستودعاً عاماً منفصلاً للفيديوهات وضع اسمه في RELEASES_REPO "
             "ورمز وصول له في RELEASES_TOKEN.")


def verify_public_url(url):
    """يتأكد أن الرابط يُفتح بدون أي صلاحيات (كما سيفتحه Make)."""
    for _ in range(3):
        try:
            r = requests.get(url, stream=True, timeout=60, allow_redirects=True)
            ok = r.status_code == 200
            r.close()
            if ok:
                return True
        except requests.RequestException:
            pass
        time.sleep(3)
    return False


def delete_release(repo, headers, rel_id, tag):
    ok = False
    try:
        r = requests.delete(f"{GITHUB_API}/repos/{repo}/releases/{rel_id}", headers=headers, timeout=60)
        ok = r.status_code in (204, 404)
        requests.delete(f"{GITHUB_API}/repos/{repo}/git/refs/tags/{tag}", headers=headers, timeout=60)
    except requests.RequestException as e:
        log(f"   ⚠️ تعذّر حذف {tag}: {e}")
    return ok


def list_reel_releases(repo, headers):
    items, page = [], 1
    while True:
        r = requests.get(f"{GITHUB_API}/repos/{repo}/releases", headers=headers,
                         params={"per_page": 100, "page": page}, timeout=60)
        if r.status_code != 200:
            raise RuntimeError(f"HTTP {r.status_code}: {r.text[:150]}")
        batch = r.json()
        items += [x for x in batch if str(x.get("tag_name", "")).startswith(RELEASE_PREFIX)]
        if len(batch) < 100:
            return items
        page += 1


def cleanup_old_releases(repo, headers, grace_hours=0.0, strict=False):
    """يحذف فيديوهات GitHub التي مضى عليها RETENTION_HOURS ساعة (بوسوم reel- فقط).
    أثناء الإنتاج لا يُوقف الفشل هنا التشغيل (strict=False) كي لا يضيع تحديث progress."""
    try:
        now = datetime.now(timezone.utc)
        removed = 0
        for rel in list_reel_releases(repo, headers):
            ts = rel.get("published_at") or rel.get("created_at") or ""
            try:
                age_h = (now - datetime.fromisoformat(ts.replace("Z", "+00:00"))).total_seconds() / 3600
            except ValueError:
                continue
            if age_h >= RETENTION_HOURS - grace_hours:
                if delete_release(repo, headers, rel["id"], rel["tag_name"]):
                    removed += 1
        log(f"   🧹 حُذف {removed} فيديو منتهي الصلاحية (أقدم من {RETENTION_HOURS:g} ساعة)")
    except (requests.RequestException, RuntimeError) as e:
        if strict:
            fail(f"فشل تنظيف GitHub: {e}")
        log(f"   ⚠️ تعذّر تنظيف الفيديوهات القديمة (غير حرج): {e}")


def publish_to_github(video_path, cover_path, video_id):
    repo, headers = gh_settings()
    tag = f"{RELEASE_PREFIX}{TABLE}-{video_id}-{datetime.now(timezone.utc):%Y%m%d-%H%M%S}"
    r = requests.post(f"{GITHUB_API}/repos/{repo}/releases", headers=headers, timeout=60, json={
        "tag_name": tag, "name": f"Reel {TABLE} {video_id}", "draft": False, "prerelease": False,
        "body": f"تُحذف تلقائياً بعد {RETENTION_HOURS:g} ساعة.",
    })
    if r.status_code != 201:
        fail(f"فشل إنشاء Release على GitHub: HTTP {r.status_code} {r.text[:200]}")
    rel = r.json()
    upload_base = rel["upload_url"].split("{")[0]

    def upload(path, name, ctype):
        last = ""
        for attempt in range(1, 4):
            try:
                with open(path, "rb") as f:
                    u = requests.post(upload_base, params={"name": name}, data=f, timeout=900,
                                      headers={**headers, "Content-Type": ctype})
                if u.status_code == 201:
                    return u.json()["browser_download_url"]
                last = f"HTTP {u.status_code}: {u.text[:150]}"
            except requests.RequestException as e:
                last = str(e)
            log(f"   ⚠️ محاولة رفع {attempt} فشلت ({last[:120]})")
            time.sleep(5 * attempt)
        raise RuntimeError(last)

    try:
        video_url = upload(video_path, f"reel_{video_id}.mp4", "video/mp4")
        cover_url = upload(cover_path, f"cover_{video_id}.jpg", "image/jpeg") if SEND_COVER else ""
    except RuntimeError as e:
        delete_release(repo, headers, rel["id"], tag)
        fail(f"فشل رفع الفيديو إلى GitHub: {e}")
    if not verify_public_url(video_url):
        delete_release(repo, headers, rel["id"], tag)
        fail("رابط الفيديو لا يُفتح علناً (هل المستودع خاص؟). لم يُرسل شيء إلى Make.")
    return {"repo": repo, "headers": headers, "rel_id": rel["id"], "tag": tag,
            "video_url": video_url, "cover_url": cover_url}


def send_link_to_make(video_url, cover_url, caption, video_id):
    url = os.getenv("MAKE_WEBHOOK_URL", "").strip()
    if not url:
        fail(webhook_missing_msg())
    expires = (datetime.now(timezone.utc) + timedelta(hours=RETENTION_HOURS)).strftime("%Y-%m-%dT%H:%M:%SZ")
    payload = {"video_url": video_url, "caption": caption, "video_id": int(video_id), "table": TABLE,
               "expires_at": expires}
    if cover_url:
        payload["cover_url"] = cover_url
    last = ""
    for attempt in range(1, 4):
        try:
            r = requests.post(url, json=payload, timeout=60)
            if 200 <= r.status_code < 300:
                log(f"   ✅ Make.com ردّ: {r.status_code} {r.text[:80]!r}")
                return
            last = f"HTTP {r.status_code}: {r.text[:300]}"
            if r.status_code < 500 and r.status_code != 429:
                break
        except requests.RequestException as e:
            last = str(e)
        log(f"   ⚠️ محاولة إرسال {attempt} فشلت ({last[:150]})")
        time.sleep(8 * attempt)
    fail(f"فشل الإرسال إلى Make.com: {last}")


# ----------------------------------------------------------------------------
# البرنامج الرئيسي
# ----------------------------------------------------------------------------
def main():
    if "--cleanup" in sys.argv:
        repo, headers = gh_settings()
        cleanup_old_releases(repo, headers, strict=True)
        return
    if DELIVERY_MODE not in ("link", "file"):
        fail("DELIVERY_MODE يجب أن يكون link أو file.")
    if not shutil.which("ffmpeg") or not shutil.which("ffprobe"):
        fail("FFmpeg غير مثبّت.")
    get_fonts()

    idx = read_progress()
    log(f"▶ الجدول: {TABLE} | الصف الحالي (idx) = {idx}  → الفيديو رقم {idx + 1}")

    df = load_table(TABLE)
    if idx >= len(df):
        log(f"✅ انتهت كل الفيديوهات ({len(df)} صف). أضف صفوفاً جديدة أو صفّر progress.txt.")
        return
    row = get_row(df, idx)
    scenes, caption, video_id = row["scenes"], row["caption"], row["video_id"]
    if not caption:
        log("⚠️ عمود «الوصف» فارغ لهذا الفيديو — سيُرسل وصف فارغ.")
    log(f"   رقم الفيديو: {video_id} | المشاهد: {len(scenes) - 1} + ختام")

    # فحوص مبكرة كي لا يضيع وقت التوليد إن كان الإعداد ناقصاً
    link_mode = DELIVERY_MODE == "link"
    if not NO_UPLOAD:
        if not os.getenv("MAKE_WEBHOOK_URL", "").strip():
            fail(webhook_missing_msg())
        if link_mode:
            gh_repo, gh_headers = gh_settings()
            ensure_public_repo(gh_repo, gh_headers)
    if not MOCK_IMAGES and not (os.getenv("CF_ACCOUNT_ID", "").strip() and os.getenv("CF_API_TOKEN", "").strip()):
        fail("المتغيران CF_ACCOUNT_ID و CF_API_TOKEN مطلوبان.")
    if not (os.getenv("PEXELS_API_KEY", "").strip() or os.getenv("PIXABAY_API_KEY", "").strip()):
        if not MOCK_IMAGES:
            fail("يلزم PEXELS_API_KEY أو PIXABAY_API_KEY (أو كلاهما) لجلب مقاطع الفيديو.")
        log("⚠️ لا توجد مفاتيح Pexels/Pixabay — سيُستعاض عن المقاطع بصور وهمية (وضع التجربة).")

    rng = random.Random(RANDOM_SEED) if RANDOM_SEED else random.Random()
    music_files = pick_files(MUSIC_DIR, AUDIO_EXTS)
    if not music_files:
        fail("لا توجد ملفات موسيقى (mp3 أو wav أو m4a أو aac أو ogg أو flac) داخل مجلد music/.")
    sfx_files = pick_files(SFX_DIR, AUDIO_EXTS)
    if not sfx_files:
        log("⚠️ لا توجد مؤثرات في sfx/ — سيتم تخطي المؤثرات.")
    dust = DUST_PATH if DUST_PATH.exists() else None
    if not dust:
        log("⚠️ assets/dust.mp4 غير موجود — سيتم تخطي طبقة الغبار.")
    # موسيقى عشوائية من الملفات المرفوعة، دون تكرار آخر مقطوعة استُخدمت إن وُجد غيرها
    last_music = LAST_MUSIC_FILE.read_text(encoding="utf-8").strip() if LAST_MUSIC_FILE.exists() else ""
    music = rng.choice([m for m in music_files if m.name != last_music] or music_files)
    sfx = rng.choice(sfx_files) if sfx_files else None
    log(f"   الموسيقى: {music.name} (من {len(music_files)} ملف) | المؤثر: {sfx.name if sfx else '-'}")

    shutil.rmtree(OUT_DIR, ignore_errors=True)
    WORK_DIR.mkdir(parents=True, exist_ok=True)

    # توقيت المشاهد وحركاتها وانتقالاتها (عشوائية) تُحدَّد أولاً لأن طول المقطع المطلوب يعتمد عليها
    motion_names = pick_motions(len(scenes), rng)
    trans = pick_transitions(len(scenes) - 1, rng)
    text_fxs = pick_text_fx(len(scenes), rng)
    style = video_style(video_id)
    nominal = [scene_frames(k, sc["text"], sc["kind"]) for k, sc in enumerate(scenes)]
    extra = [int(round(trans[k][1] * FPS)) if k < len(scenes) - 1 else 0 for k in range(len(scenes))]
    log("   حركات المشاهد: " + " ، ".join(motion_names))
    log("   الانتقالات: " + " ، ".join(t[0] for t in trans))
    log("   حركات النص: " + " ، ".join(text_fxs))
    log(f"   لون التمييز: {style['hl_name']} | لون بطاقة الختام: {style['card']['name']}")

    # 1) المشهد الأول: صورة ذكاء اصطناعي (خلفية المشهد + الغلاف)
    log("\n🖼️  توليد صورة المشهد الأول...")
    raw_path = WORK_DIR / "raw_0.img"
    hook_source = ai_image(scenes[0]["prompt"], 1, raw_path, rng)
    raw_first = Image.open(raw_path).convert("RGB")
    sources = [{"kind": "image", "path": prepare_bg(raw_first, WORK_DIR / "bg_0.jpg")}]

    # الغلاف: المشهد الأول نظيف تماماً
    cover_path = WORK_DIR / "cover.jpg"
    cover_fit(raw_first, W, H).save(cover_path, "JPEG", quality=88, optimize=True)
    cover_embed = WORK_DIR / "cover_embed.jpg"          # نسخة أخف للدمج داخل الفيديو
    cover_fit(raw_first, EMBED_COVER_W, EMBED_COVER_H).save(cover_embed, "JPEG", quality=82, optimize=True)

    # 2) بقية المشاهد والختام: مقاطع من Pexels/Pixabay
    log("\n🎞️  جلب مقاطع الفيديو (Pexels / Pixabay)...")
    generic_file = TABLES_DIR / f"{TABLE}_generic_keywords.txt"       # كلمات عامة خاصة بهذا الجدول (اختياري)
    if not generic_file.exists():
        generic_file = TABLES_DIR / "generic_keywords.txt"
    finder = stock.StockFinder(log, read_used(), rng, WORK_DIR, stock.load_generic_keywords(generic_file))
    for k in range(1, len(scenes)):
        sc = scenes[k]
        need = (nominal[k] + extra[k]) / FPS * CLIP_SPEED + CLIP_MARGIN   # ثوانٍ من المقطع الأصلي
        clip = finder.find_clip(sc["keywords"], need, label=f"مشهد {sc['n']}") if finder.enabled() else None
        if clip:
            sources.append({"kind": "video", "path": clip["path"], "start": clip["start"]})
            continue
        log(f"   ⚠️ لا يوجد مقطع مناسب لمشهد {sc['n']} — صورة ذكاء اصطناعي بديلة")
        kw = stock.parse_keywords(sc.get("keywords"))
        fallback_prompt = (kw[0] if kw else "dark mysterious atmosphere") + ", dark moody cinematic"
        raw = WORK_DIR / f"raw_{k}.img"
        ai_image(fallback_prompt, k + 1, raw, rng)
        sources.append({"kind": "image",
                        "path": prepare_bg(Image.open(raw).convert("RGB"), WORK_DIR / f"bg_{k}.jpg")})

    # 3) طبقات النص + مقاطع المشاهد
    log("\n🎬 بناء المشاهد...")
    clips, frames_list = [], []
    first_frame = None
    for k, sc in enumerate(scenes):
        frames = nominal[k]
        frames_list.append(frames)
        txt_bg = WORK_DIR / f"textbg_{k}.png"
        txt_fg = WORK_DIR / f"textfg_{k}.png"
        build_text_layer(sc["text"], sc["kind"], txt_bg, txt_fg, rng, style)
        clip = WORK_DIR / f"scene_{k}.mp4"
        loop_frame = first_frame if k == len(scenes) - 1 else None   # الختام يذوب في أول إطار
        render_scene(MOTIONS[motion_names[k]], sources[k], txt_bg, txt_fg, text_fxs[k],
                     frames + extra[k], clip, loop_frame, nominal=frames)
        if k == 0:
            first_frame = WORK_DIR / "first_frame.png"
            run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
                 "-i", clip, "-frames:v", 1, first_frame])
        clips.append(clip)
        log(f"   مشهد {sc['n']}: {frames / FPS:.2f}ث ({'فيديو' if sources[k]['kind'] == 'video' else 'صورة'})")

    total = sum(frames_list) / FPS
    boundaries, acc = [], 0
    for f in frames_list[:-1]:
        acc += f
        boundaries.append(acc / FPS)
    log(f"   المدة الكلية: {total:.2f}ث | لحظات الانتقال: {[round(b, 2) for b in boundaries]}")
    music_dur = audio_duration(music)
    music_start = rng.uniform(0, music_dur - total - 1.0) if music_dur > total + 2.0 else 0.0
    log(f"   الموسيقى تبدأ من الثانية {music_start:.1f} (طول المقطوعة {music_dur:.0f}ث)")

    # 4) الدمج والصوت
    log("\n🎞️  الدمج النهائي (غبار + موسيقى + مؤثرات)...")
    base = WORK_DIR / "base.mp4"
    join_clips(clips, frames_list, trans, base)
    master = WORK_DIR / "master.mp4"
    compose_final(base, total, dust, music, sfx, boundaries, master, music_start)

    # 5) ضبط الحجم ثم حقن الغلاف
    log("\n📦 ضبط الحجم وحقن الغلاف...")
    fitted = WORK_DIR / "fitted.mp4"
    if link_mode:
        fit_for_link(master, total, cover_embed, fitted)
    else:
        fit_to_payload(master, total, cover_embed, fitted, MAKE_MAX_MB,
                       2 if SEND_COVER else 1, PAYLOAD_OVERHEAD, PAYLOAD_SAFETY)
    final_video = OUT_DIR / f"reel_{video_id}.mp4"
    attach_cover(fitted, cover_embed, final_video)
    final_cover = OUT_DIR / f"cover_{video_id}.jpg"
    shutil.copy(cover_path, final_cover)
    log(f"   الناتج: {final_video.name} ({final_video.stat().st_size / 1e6:.2f}MB)")

    def _save_hook_to_library():
        """بعد نجاح النشر فقط: تُحفظ صورة المشهد الأول في المكتبة إن كانت من Cloudflare فعلاً."""
        if hook_source != "cloudflare":
            return
        try:
            name = save_to_library(raw_first, scenes[0]["prompt"], video_id)
            log(f"   📚 حُفظت الصورة في المكتبة: {name} ({len(list(LIBRARY_DIR.glob('*.jpg')))} صورة)")
        except OSError as e:
            log(f"   ⚠️ تعذّر الحفظ في المكتبة (غير حرج): {e}")

    # 6) التسليم إلى Make
    if NO_UPLOAD:
        log("\n⏭️  NO_UPLOAD مفعّل: لا رفع ولا إرسال ولا تحديث للتقدم.")
        return

    if APPEND_CREDITS and finder.credits:
        names = sorted({f"{a} ({p.capitalize()})" if a else p.capitalize() for p, a, _ in finder.credits})
        caption = (caption + "\n\n🎥 Footage: " + ", ".join(names)).strip()

    if link_mode:
        log("\n☁️  رفع الفيديو إلى GitHub Releases...")
        pub = publish_to_github(final_video, final_cover, video_id)
        log(f"   الرابط: {pub['video_url']}")
        log("\n🚀 إرسال الرابط إلى Make.com...")
        try:
            send_link_to_make(pub["video_url"], pub["cover_url"], caption, video_id)
        except SystemExit:
            delete_release(pub["repo"], pub["headers"], pub["rel_id"], pub["tag"])
            raise
        write_progress(idx + 1)
        append_used(finder.used_now)
        write_last_music(music.name)
        _save_hook_to_library()
        log("\n🧹 حذف الفيديوهات المنتهية من GitHub...")
        cleanup_old_releases(pub["repo"], pub["headers"], grace_hours=RUN_CLEANUP_GRACE_HOURS)
    else:
        log("\n🚀 الإرسال إلى Make.com...")
        send_to_make(final_video, final_cover, caption, video_id)
        write_progress(idx + 1)
        append_used(finder.used_now)
        write_last_music(music.name)
        _save_hook_to_library()

    log(f"\n✅ تم. progress.txt = {idx + 1}")


if __name__ == "__main__":
    main()
