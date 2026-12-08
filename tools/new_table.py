#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
إنشاء جدول جديد داخل المشروع مع ملف workflow وحالة مستقلة له.

الاستعمال:
    python tools/new_table.py NAME            # مثال: python tools/new_table.py fr
    python tools/new_table.py NAME --no-example   # بدون نسخ جدول مثال إلى tables/NAME.csv

ينشئ:
    .github/workflows/generate_NAME.yml   ملف تشغيل خاص بالجدول
    state/NAME/                           progress.txt (0) و used_clips.txt و last_music.txt
    tables/NAME.csv                       نسخة من جدول مثال (tables_example/NAME.csv إن وُجد وإلا ar.csv)
"""
import re
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    if len(args) != 1:
        sys.exit(__doc__)
    name = args[0]
    if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
        sys.exit("❌ اسم الجدول يجب أن يتكوّن من أحرف لاتينية وأرقام و - و _ فقط (مثل fr أو ar_page2).")

    secret = "MAKE_WEBHOOK_URL_" + re.sub(r"[^A-Za-z0-9]", "_", name).upper()
    wf_dir = ROOT / ".github" / "workflows"
    wf_dir.mkdir(parents=True, exist_ok=True)
    wf = wf_dir / f"generate_{name}.yml"
    if wf.exists():
        print(f"• ملف التشغيل موجود مسبقاً (لم يُغيَّر): {wf.relative_to(ROOT)}")
    else:
        text = (ROOT / "tools" / "workflow_template.yml").read_text(encoding="utf-8")
        wf.write_text(text.replace("@@TABLE@@", name).replace("@@SECRET@@", secret), encoding="utf-8")
        print(f"✅ أُنشئ ملف التشغيل: {wf.relative_to(ROOT)}")

    state = ROOT / "state" / name
    state.mkdir(parents=True, exist_ok=True)
    for fname, content in (("progress.txt", "0"), ("used_clips.txt", ""), ("last_music.txt", "")):
        f = state / fname
        if not f.exists():
            f.write_text(content, encoding="utf-8")
    print(f"✅ مجلد الحالة جاهز: state/{name}/")

    table_exists = any((ROOT / "tables" / f"{name}{ext}").exists() for ext in (".xlsx", ".csv"))
    example = ROOT / "tables_example" / f"{name}.csv"
    if not example.exists():
        example = ROOT / "tables_example" / "ar.csv"
    if table_exists:
        print(f"• الجدول موجود: tables/{name}.xlsx أو .csv")
    elif "--no-example" not in flags and example.exists():
        (ROOT / "tables").mkdir(exist_ok=True)
        shutil.copy(example, ROOT / "tables" / f"{name}.csv")
        print(f"✅ نُسخ جدول مثال إلى tables/{name}.csv — استبدله بجدولك (أو ارفع tables/{name}.xlsx)")
    else:
        print(f"⚠️ لا يوجد جدول بعد: ضع tables/{name}.xlsx أو tables/{name}.csv")

    print(f"""
الخطوات التالية:
  1) ضع جدولك في tables/{name}.xlsx (أو .csv).
  2) أضف في GitHub (Settings → Secrets and variables → Actions) السر {secret}
     ورابطه رابط Webhook لسيناريو Make الخاص بهذا الجدول (إلزامي، ولا يوجد رابط بديل عام).
  3) (اختياري) كلمات بحث عامة خاصة به: tables/{name}_generic_keywords.txt
  4) ارفع التغييرات إلى GitHub ثم شغّل Generate Reel — {name} (جرّب dry_run أولاً).
  5) للتشغيل من cron job: POST إلى
     https://api.github.com/repos/OWNER/REPO/actions/workflows/generate_{name}.yml/dispatches
     والجسم {{"ref":"main"}}.""")


if __name__ == "__main__":
    main()
