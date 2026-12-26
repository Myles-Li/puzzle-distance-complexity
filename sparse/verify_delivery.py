# SPDX-License-Identifier: MIT
"""从空目录核对滑步、平均界和条件计数。仅依赖 Python 标准库和 Lean 4.8。

默认核对共享运输与预排。复核整篇论文可在 sparse 目录执行
python -B -X utf8 verify_delivery.py lean sparse.CrossMain sparse.MeanMain AvgStats AvgLimit AvgFortyTwo SteerExec
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TARGETS = ["sparse.Delivery", "sparse.PlacementRun"]

# 每个实际进入依赖图的关键模块都要打印其入口公理，避免遗漏整条分支。
ENTRIES = {
    "sparse.Delivery": {"SharedGrid.delivery"},
    "sparse.PlacementRun": {"SharedGrid.placement"},
    "models.FreightFinal": {"Freight.square_bound"},
    "sparse.MeanComplete": {"Ticket.Scale.complete"},
    "sparse.MeanMain": {"Ticket.Scale.main"},
    "sparse.CrossComplete": {"Ticket.Fold.Unit.complete"},
    "sparse.CrossMain": {"Ticket.Fold.Unit.main"},
    "AvgStats": {"BoardSpread.statistics"},
    "AvgFortyTwo": {"BoardSpread.forty_two"},
    "AvgLimit": {"BoardSpread.explicit_tail"},
    "SteerMass": {"BoardSpread.Steer.moment"},
    "SteerResult": {"BoardSpread.Steer.planned", "BoardSpread.Steer.every_size"},
    "SteerParity": {"BoardSpread.Steer.badCount_eq"},
    "SteerTable": {"BoardSpread.Steer.consult_eq"},
    "SteerCount": {"BoardSpread.Steer.score_fast"},
    "SteerExec": {"BoardSpread.Steer.execute_eq"},
}


def module(name):
    """项目根目录下带子目录名的模块，与 formal/ 内不带子目录名的模块。"""
    rel = Path(*name.split(".")).with_suffix(".lean")
    if (ROOT/rel).is_file():
        return ROOT, rel
    if (ROOT/"formal"/rel).is_file():
        return ROOT/"formal", rel
    if (ROOT/"audit"/rel).is_file():
        return ROOT/"audit", rel
    raise FileNotFoundError(name)


def run(compiler, targets):
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(dir=HERE, prefix="lean-test-") as cache:
        env["LEAN_PATH"] = cache
        print(subprocess.check_output([compiler, "--version"], encoding="utf-8").strip(), flush=True)
        seen = set()
        chain = []
        finals = set()

        def compile_one(name):
            if name in seen or name == "Init" or name.startswith("Init."):
                return
            if name in chain:
                raise RuntimeError(("模块循环",chain,name))
            chain.append(name)
            base, rel = module(name)
            src = (base/rel).read_bytes()
            txt = src.decode("utf-8-sig")
            for dep in re.findall(r"(?m)^\s*import\s+([\w.]+)",txt):
                compile_one(dep)
            out = Path(cache)/rel.with_suffix(".olean")
            out.parent.mkdir(parents=True,exist_ok=True)
            proc = subprocess.run([compiler, "-o", str(out), str(rel)], cwd=base, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  encoding="utf-8")
            print(name,sha256(src).hexdigest(),flush=True)
            if proc.stdout.strip():
                print(proc.stdout.strip(),flush=True)
            if proc.returncode or "sorryAx" in proc.stdout or not out.exists():
                raise RuntimeError(("编译或公理检查失败",name))
            for thm, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",proc.stdout):
                used = set(axioms.split(", "))
                if not used <= {"Classical.choice","propext","Quot.sound"}:
                    raise RuntimeError(("使用额外公理",thm,used))
                finals.add(thm)
            chain.pop()
            seen.add(name)

        for name in targets:
            compile_one(name)
        required = set().union(*(ENTRIES.get(name, set()) for name in seen))
        # 完整计数入口须能沿依赖图回溯到实际滑步与确定性预算。
        if "SteerCount" in seen or "SteerExec" in seen:
            for anchor in ("SteerMass", "SteerResult", "SteerParity", "SteerTable", "SteerCount"):
                required.update(ENTRIES[anchor])
        if not required <= finals:
            raise RuntimeError(("缺少入口公理打印", required-finals))
        print("必核入口", len(required), "项", " ".join(sorted(required)))
        print("净编译成功，模块",len(seen),"项，公理核查",len(finals),"项")


if __name__ == "__main__":
    tool = sys.argv[1] if len(sys.argv)>1 else os.getenv("LEAN") or shutil.which("lean")
    if not tool:
        raise SystemExit("请提供 Lean 4.8 的可执行文件路径，或设置 LEAN 环境变量")
    run(tool, TARGETS + sys.argv[2:])
