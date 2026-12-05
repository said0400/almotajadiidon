# -*- coding: utf-8 -*-
"""
جلب مقاطع الفيديو من Pexels و Pixabay.

لكل مشهد: يبحث بكلمات المشهد المفتاحية بالترتيب (Pexels ثم Pixabay لكل كلمة)،
فإن لم يجد يبحث بكلمات عامة، ثم يسمح بالمقاطع العمودية، ثم بإعادة استخدام مقطع سبق استخدامه.
إن لم يجد شيئاً يرجع None ليستعمل المشروع صورة ذكاء اصطناعي بديلة.

متغيرات البيئة:
  PEXELS_API_KEY, PIXABAY_API_KEY   (مفتاح واحد على الأقل)
  PEXELS_API_URL, PIXABAY_API_URL   (اختياري: للتجربة على خادم وهمي)
"""

import json
import os
import re
import subprocess
import time
from pathlib import Path

import requests

PEXELS_URL = os.getenv("PEXELS_API_URL", "https://api.pexels.com/v1/videos/search")
PIXABAY_URL = os.getenv("PIXABAY_API_URL", "https://pixabay.com/api/videos/")
USER_AGENT = {"User-Agent": "reels-automation/1.0"}

PREFERRED_LONG_SIDE = 1920          # نفضّل ملفاً طوله الأطول قريب من 1080p
MIN_LONG_SIDE = 1280                # أقل من HD يُتجاهل
MAX_LONG_SIDE = 2560                # نتجنب 4K ما دام يوجد أصغر
MAX_CLIP_MB = 150                   # لا نحمّل ملفاً أكبر من هذا
RESULTS_PER_PAGE = 40
POOL_SIZE = 6                       # نختار عشوائياً من أفضل N نتائج صالحة
GENERIC_PER_STAGE = 6               # عدد الكلمات العامة التي تُجرَّب في كل مرحلة

# كلمات عامة (داكنة وغامضة تناسب علم النفس) تُستعمل إن لم يُوجد شيء بكلمات الجدول.
# يمكن استبدالها بملف tables/generic_keywords.txt (كلمة أو عبارة في كل سطر).
GENERIC_KEYWORDS = [
    "dark moody atmosphere", "night city lights", "foggy forest", "ocean waves night",
    "starry night sky", "rain on window night", "dark clouds timelapse", "silhouette sunset",
    "candle flame dark", "smoke dark background", "lonely road night", "mountain mist",
    "dark water ripples", "city skyline night", "abstract particles dark", "moonlight clouds",
    "empty street night", "storm clouds", "sunrise fog", "light rays dust",
]

EMPTY = {"", "—", "–", "-", "--", "nan", "none", "null"}


def parse_keywords(value):
    """نص مفصول بفواصل (، , ; أو أسطر) ← قائمة كلمات نظيفة بلا تكرار."""
    if value is None:
        return []
    out, seen = [], set()
    for part in re.split(r"[,،;\n]+", str(value)):
        w = re.sub(r"\s+", " ", part).strip()[:100]
        if w.lower() in EMPTY or w.lower() in seen:
            continue
        seen.add(w.lower())
        out.append(w)
    return out


def best_file(options, orientation):
    """يختار أنسب ملف (w, h, url) لاتجاه معيّن: HD وأقرب لـ 1080p، ويتجنب 4K إن أمكن."""
    ok = []
    for w, h, url in options:
        if not (w and h and url):
            continue
        if orientation == "landscape" and not w > h:
            continue
        if orientation == "portrait" and not h > w:
            continue
        ok.append((max(w, h), w, h, url))
    if not ok:
        return None
    within = [o for o in ok if MIN_LONG_SIDE <= o[0] <= MAX_LONG_SIDE]
    if within:
        pick = min(within, key=lambda o: abs(o[0] - PREFERRED_LONG_SIDE))
    else:
        bigger = [o for o in ok if o[0] > MAX_LONG_SIDE]
        if not bigger:
            return None                      # كل الملفات أقل من HD
        pick = min(bigger, key=lambda o: o[0])
    return pick[1], pick[2], pick[3]


class StockFinder:
    def __init__(self, log, history, rng, work_dir, generic=None):
        self.log = log
        self.history = set(history)          # مقاطع استُخدمت في فيديوهات سابقة
        self.used_now = set()                # مقاطع هذا الفيديو
        self.bad = set()                     # مقاطع فشل تنزيلها أو قصيرة
        self.rng = rng
        self.work = Path(work_dir)
        self.generic = list(generic or GENERIC_KEYWORDS)
        self.keys = {"pexels": os.getenv("PEXELS_API_KEY", "").strip(),
                     "pixabay": os.getenv("PIXABAY_API_KEY", "").strip()}
        self.disabled = set()
        self.cache = {}
        self.credits = []                    # (المزوّد، اسم المصوّر، رابط الصفحة)

    # ------------------------------------------------------------------ البحث
    def enabled(self):
        return [p for p in ("pexels", "pixabay") if self.keys[p] and p not in self.disabled]

    def _http_get(self, provider, url, **kw):
        headers = {**USER_AGENT, **kw.pop("headers", {})}
        for attempt in (1, 2):
            try:
                r = requests.get(url, timeout=30, headers=headers, **kw)
            except requests.RequestException as e:
                self.log(f"   ⚠️ {provider}: خطأ اتصال ({e})")
                return None
            if r.status_code == 200:
                return r
            if r.status_code in (401, 403):
                self.log(f"   ⚠️ {provider}: المفتاح مرفوض (HTTP {r.status_code}) — سيتم تخطيه")
                self.disabled.add(provider)
                return None
            if r.status_code == 429:
                if provider == "pixabay" and attempt == 1:
                    self.log("   ⏳ Pixabay: تجاوز حد الطلبات، انتظار 20 ثانية...")
                    time.sleep(20)
                    continue
                self.log(f"   ⚠️ {provider}: تجاوز حد الطلبات — سيتم تخطيه في هذا التشغيل")
                self.disabled.add(provider)
                return None
            self.log(f"   ⚠️ {provider}: HTTP {r.status_code}")
            return None
        return None

    def _raw_pexels(self, query, orientation):
        r = self._http_get("pexels", PEXELS_URL, headers={"Authorization": self.keys["pexels"]},
                           params={"query": query, "orientation": orientation, "size": "small",
                                   "per_page": RESULTS_PER_PAGE})
        out = []
        for v in (r.json().get("videos", []) if r is not None else []):
            options = [(f.get("width"), f.get("height"), f.get("link"))
                       for f in v.get("video_files", []) if f.get("file_type") == "video/mp4"]
            out.append({"key": f"pexels:{v.get('id')}", "provider": "pexels",
                        "duration": float(v.get("duration") or 0), "options": options,
                        "page": v.get("url", ""), "author": (v.get("user") or {}).get("name", "")})
        return out

    def _raw_pixabay(self, query):
        r = self._http_get("pixabay", PIXABAY_URL,
                           params={"key": self.keys["pixabay"], "q": query[:100], "video_type": "all",
                                   "safesearch": "true", "per_page": 50})
        out = []
        for h in (r.json().get("hits", []) if r is not None else []):
            options = [(v.get("width"), v.get("height"), v.get("url"))
                       for v in (h.get("videos") or {}).values() if isinstance(v, dict)]
            out.append({"key": f"pixabay:{h.get('id')}", "provider": "pixabay",
                        "duration": float(h.get("duration") or 0), "options": options,
                        "page": h.get("pageURL", ""), "author": h.get("user", "")})
        return out

    def search(self, provider, query, orientation):
        """نتائج بحث (مخزّنة مؤقتاً داخل التشغيل لتقليل الطلبات) مع اختيار الملف المناسب للاتجاه."""
        ck = (provider, query.lower(), orientation if provider == "pexels" else "")
        if ck not in self.cache:
            self.cache[ck] = (self._raw_pexels(query, orientation) if provider == "pexels"
                              else self._raw_pixabay(query))
        out = []
        for c in self.cache[ck]:
            bf = best_file(c["options"], orientation)
            if bf:
                out.append({**c, "width": bf[0], "height": bf[1], "url": bf[2]})
        return out

    # ------------------------------------------------------------- الاختيار
    def _eligible(self, cands, need, allow_history):
        out = []
        for c in cands:
            if c["key"] in self.used_now or c["key"] in self.bad:
                continue
            if not allow_history and c["key"] in self.history:
                continue
            if c["duration"] and c["duration"] < need + 0.3:
                continue
            out.append(c)
        return out

    def find_clip(self, keywords, need, label=""):
        """يرجع {path, key, start, ...} أو None. need = الثواني اللازمة من المقطع الأصلي."""
        kws = parse_keywords(keywords)
        generic = self.rng.sample(self.generic, min(GENERIC_PER_STAGE, len(self.generic)))
        stages = [("landscape", kws, False), ("portrait", kws, False),
                  ("landscape", generic, False), ("portrait", generic, False),
                  ("landscape", kws, True), ("landscape", generic, True)]
        for orientation, words, reuse in stages:
            for w in words:
                for provider in self.enabled():
                    cands = self._eligible(self.search(provider, w, orientation), need, reuse)
                    pool = cands[:POOL_SIZE]
                    self.rng.shuffle(pool)
                    for c in pool[:3]:
                        got = self.download(c, need)
                        if got:
                            kind = "كلمة المشهد" if words is kws else "كلمة عامة"
                            self.log(f"   🎞️  {label}: {provider} ← «{w}» ({kind}"
                                     f"{'، عمودي' if orientation == 'portrait' else ''}"
                                     f"{'، أُعيد استخدامه' if reuse else ''}) "
                                     f"{got['width']}×{got['height']} {got['duration']:.0f}ث")
                            return got
        return None

    # --------------------------------------------------------------- التنزيل
    def download(self, cand, need):
        path = self.work / ("stock_" + re.sub(r"[^\w]+", "_", cand["key"]) + ".mp4")
        try:
            with requests.get(cand["url"], stream=True, timeout=(15, 180), headers=USER_AGENT) as r:
                if r.status_code != 200:
                    raise RuntimeError(f"HTTP {r.status_code}")
                if int(r.headers.get("Content-Length") or 0) > MAX_CLIP_MB * 1_000_000:
                    raise RuntimeError("الملف كبير جداً")
                size = 0
                with open(path, "wb") as f:
                    for chunk in r.iter_content(1 << 20):
                        size += len(chunk)
                        if size > MAX_CLIP_MB * 1_000_000:
                            raise RuntimeError("الملف كبير جداً")
                        f.write(chunk)
            info = self._probe(path)
        except (requests.RequestException, RuntimeError, OSError, ValueError) as e:
            self.log(f"   ⚠️ تعذّر تنزيل {cand['key']}: {e}")
            self.bad.add(cand["key"])
            return None
        if not info or info["duration"] < need + 0.3:
            self.bad.add(cand["key"])
            return None
        self.used_now.add(cand["key"])
        self.credits.append((cand["provider"], cand["author"], cand["page"]))
        start = self.rng.uniform(0, max(0.0, info["duration"] - need - 0.2))
        return {"path": path, "key": cand["key"], "provider": cand["provider"],
                "duration": info["duration"], "width": info["width"], "height": info["height"],
                "start": start, "author": cand["author"], "page": cand["page"]}

    @staticmethod
    def _probe(path):
        p = subprocess.run(["ffprobe", "-v", "error", "-select_streams", "v:0",
                            "-show_entries", "stream=width,height:format=duration", "-of", "json", str(path)],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if p.returncode != 0:
            return None
        d = json.loads(p.stdout or "{}")
        st = (d.get("streams") or [{}])[0]
        try:
            return {"width": int(st["width"]), "height": int(st["height"]),
                    "duration": float(d["format"]["duration"])}
        except (KeyError, ValueError, TypeError):
            return None


def load_generic_keywords(path):
    """يقرأ tables/generic_keywords.txt إن وُجد (سطر لكل كلمة)، وإلا القائمة الافتراضية."""
    path = Path(path)
    if path.exists():
        words = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines()
                 if ln.strip() and not ln.strip().startswith("#")]
        if words:
            return words
    return list(GENERIC_KEYWORDS)
