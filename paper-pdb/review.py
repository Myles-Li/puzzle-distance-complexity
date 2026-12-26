"""双语预印本独立复编、元数据检查与逐页渲染比较。"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_pdf import inspect

HOME = Path(__file__).resolve().parent
INPUT = ("jmlr2e.sty", "build.py", "check_pdf.py", "references.bib")
DPI = 96


def digest(p: Path) -> str:
    return sha256(p.read_bytes()).hexdigest()


def command(where: Path, *args) -> str:
    x = subprocess.run(args, cwd=where, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    # 中文排版读取系统字体时产生的绝对路径提示不涉及版心或公式。
    report = "\n".join(line for line in x.stdout.splitlines() if "accessing absolute path" not in line)
    if x.returncode:
        raise RuntimeError(report)
    return report


def render(p: Path, dest: Path, stem: str, pages: int) -> list[Path]:
    # 每页单独存档。新编的版本独立再渲染一次，避免 PDF 制作日期差异掩盖页面一致性。
    command(dest, "pdftoppm", "-r", str(DPI), "-png", str(p), stem)
    paths = [dest / f"{stem}-{i:02d}.png" for i in range(1, pages + 1)]
    if not all(x.exists() for x in paths):
        raise RuntimeError("没有取得全部页面图像")
    return paths


def audit(lang: str, cache: bool, save: bool) -> dict:
    name = "paper" if lang == "en" else "paper-zh"
    reference = HOME / (name + ".pdf")
    sources = [HOME / x for x in INPUT] + [HOME / (name + ".tex")] + sorted(HOME.glob(f"*-{lang}.tex"))
    manifest = {x.name: digest(x) for x in sources}
    with tempfile.TemporaryDirectory(prefix="pdb-proof-", dir=HOME) as directory:
        tmp = Path(directory)
        for src in sources:
            shutil.copy2(src, tmp / src.name)
        flags = ["--cached"] if cache else []
        log = command(tmp, sys.executable, "-B", "-X", "utf8", "build.py", name + ".tex", *flags)
        fresh = tmp / (name + ".pdf")
        count, fonts, errors = inspect(fresh)
        if errors:
            raise RuntimeError(errors)
        if inspect(reference) != (count, fonts, errors):
            raise RuntimeError("交付版与复编版的 PDF 检查不一致")
        images = render(fresh, tmp, "new", count)
        old = render(reference, tmp, "old", count)
        changed = [i for i, (a, b) in enumerate(zip(images, old), 1) if digest(a) != digest(b)]
        if changed:
            raise RuntimeError(f"两版排印存在差异，页码 {changed}")
        if manifest != {x.name: digest(x) for x in sources}:
            raise RuntimeError("检查中源文件发生变化")
        if save:
            preview = HOME / "preview"
            preview.mkdir(exist_ok=True)
            for i, x in enumerate(images, 1):
                shutil.copy2(x, preview / f"view-{lang}-{i:02d}.png")
        result = {"lang": lang, "dpi": DPI, "pages": count, "fonts": fonts, "errors": errors,
                  "engine": command(tmp, "tectonic", "--version").strip(),
                  "warnings": [line for line in log.splitlines() if line.startswith("warning:")],
                  "sources": manifest, "pdf": digest(reference), "rebuilt": digest(fresh),
                  "same_render": not changed, "pngs": [digest(x) for x in images]}
    (HOME / f"review-{lang}.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lang", choices=("en", "zh"))
    parser.add_argument("--online", action="store_true", help="允许下载本地缓存缺少的 TeX 资源")
    parser.add_argument("--preview", action="store_true", help="保存每页 PNG 用于目检")
    args = parser.parse_args()
    for language in [args.lang] if args.lang else ["en", "zh"]:
        result = audit(language, not args.online, args.preview)
        print({k: v for k, v in result.items() if k not in {"sources", "pngs"}}, flush=True)
