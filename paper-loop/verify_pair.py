"""在独立目录复编译两份 TeX，核查版式及中英文交叉引用结构。"""
from __future__ import annotations
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STEMS = ("paper", "paper-zh")
RULES = {
    "labels": r"\\label\{([^}]*)\}",
    "references": r"\\(?:eqref|ref)\{([^}]*)\}",
    "environments": r"\\(?:begin|end)\{([^}]*)\}",
    "citations": r"\\cite[pt](?:\[[^\]]*\])?\{([^}]*)\}",
    "code": r"\\code\{([^}]*)\}",
}


def verify_structure() -> None:
    texts = [(ROOT / (stem + ".tex")).read_text(encoding="utf-8") for stem in STEMS]
    checks = {}
    for name, pattern in RULES.items():
        left, right = [re.findall(pattern, body) for body in texts]
        if left != right:
            raise SystemExit(f"两份 TeX 的 {name} 序列不同。")
        checks[name] = left
        print(f"{name} = {len(left)}")
    labels = set(checks["labels"])
    if len(labels) != len(checks["labels"]) or set(checks["references"]) - labels:
        raise SystemExit("发现重复或未定义的交叉引用标签。")
    bib = (ROOT / "references.bib").read_text(encoding="utf-8")
    keys = re.findall(r"@\w+\{([^,\s]+),", bib)
    if set(keys) != set(checks["citations"]) or len(keys) != len(set(keys)):
        raise SystemExit("参考文献库与引用键不一致。")
    print(f"unique bibliography entries = {len(keys)}")


def run_logged(log_name: str, *args: str) -> None:
    # 所有子进程使用当前 Python 解释器，避免 Windows 下混用两套依赖。
    proc = subprocess.run([sys.executable, "-B", "-X", "utf8", *args],
                          cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace")
    (ROOT / log_name).write_text(proc.stdout, encoding="utf-8")
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(proc.returncode)
    print(log_name, proc.stdout.strip().splitlines()[-1], flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="仅用已有的 Tectonic 缓存")
    parser.add_argument("--check-only", action="store_true", help="核查现有 PDF，不重新编译")
    args = parser.parse_args()
    verify_structure()
    for stem in STEMS:
        if not args.check_only:
            options = ["--cached"] if args.cached else []
            run_logged(stem + "-build.log", "build.py", stem + ".tex", *options)
        run_logged(stem + "-check.log", "check_pdf.py", stem + ".pdf")
    for name in ["jmlr2e.sty", "references.bib", "paper.tex", "paper-zh.tex", "paper.pdf", "paper-zh.pdf"]:
        digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        print(digest, name)
    print("PASS。仍需独立核对数学论证并查看各页渲染。")


if __name__ == "__main__":
    main()
