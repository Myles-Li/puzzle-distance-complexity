#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""核对双语文稿、编译记录、数值记录与源文件的对应关系，可打包本地复核材料。"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HOME = Path(__file__).resolve().parent
ROOT = HOME.parent
CODE = ROOT / "certificate"
PROOF = CODE / "payer-roster-proof.json"
CORE = CODE / "payer-claims-proof.json"
MANIFEST = HOME / "依赖清单.tsv"
ARCHIVE = HOME / "pdb-supplement.zip"
sys.path.insert(0, str(CODE))
import verify_roster  # noqa: E402
import verify_upper  # noqa: E402

CLAIMS = (
    "th:main", "def:joint", "th:budget", "port:lemma", "up:geo",
    "th:signed", "cor:signed", "th:exact", "th:roster",
)
EXPORTS = {
    "Geo.PDB.complete", "Geo.PDB.scale", "Geo.PDB.slice", "Geo.PDB.interval",
    "Geo.PDB.bounds", "Geo.bit_growth", "Geo.Comb.large", "Geo.Comb.collected",
    "Geo.Axis.optimal_prefix", "Geo.Axis.Panels.force", "Geo.Axis.mixture_check",
    "Geo.Wind.equivalence", "Geo.Wind.aggregate_check", "Geo.Cut.one_bit",
    "Geo.Drift.supported", "Geo.Drift.finite_symmetrize", "Geo.Drift.exact_conversion",
    "Geo.Drift.boundary", "Geo.Cut.sharp", "Geo.Cut.no_scan",
    "Geo.Roster.necessary", "Geo.Roster.additions", "Geo.Roster.md_exact",
    "Geo.Roster.solvable", "Geo.Roster.high", "Geo.Roster.upper",
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def source(lang, check_pdf):
    stem = "paper" if lang == "en" else "paper-zh"
    files = []

    # 只展开正文中的本地 input，逐篇对照标签、交叉引用、正文所引文献。
    def expand(name):
        path = HOME / (name+".tex")
        require(path.parent==HOME and path not in files, f"重复或越界输入 {name}")
        files.append(path)
        return re.sub(r"\\input\{([^{}]+)\}", lambda m: expand(m[1]), path.read_text(encoding="utf-8"))

    content = expand(stem)
    labels = re.findall(r"\\label\{([^{}]+)\}", content)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^{}]+)\}", content))
    cites = {key.strip() for block in re.findall(r"\\cite[tp]?\{([^{}]+)\}", content)
             for key in block.split(",")}
    bib = HOME / "references.bib"
    keys = re.findall(r"^@\w+\{([^,]+),", bib.read_text(encoding="utf-8"), re.M)
    numbered = re.findall(r"\\begin\{(?:theorem|lemma|definition|corollary|zthm|zlem|zdef|zcor)\}"
                          r"\\label\{([^{}]+)\}", content)
    require(tuple(numbered)==CLAIMS, (lang,numbered))
    require(len(set(labels))==len(labels), f"{lang} 标签重名")
    require(refs<=set(labels), (lang,refs-set(labels)))
    require("sec:signed" in refs, "负价小节没有接入引言")
    require(len(keys)==len(set(keys)) and cites==set(keys), (lang,cites^set(keys)))
    require("pommerening2015" in cites, "缺少一般费用分摊原文")
    files += [bib, HOME/"jmlr2e.sty", HOME/"build.py", HOME/"check_pdf.py"]
    print(lang, f"{len(labels)} 个标签，{len(refs)} 个被引用标签，{len(cites)} 条参考文献，命题序列 {numbered}")
    if check_pdf:
        pdf = HOME/(stem+".pdf")
        record = HOME/("review-"+lang+".json")
        qa = read(record)
        require(qa["sources"]=={p.name:digest(p) for p in files}, f"{lang} 复编后源码变化")
        require(not qa["errors"] and not qa["warnings"], (lang,qa["errors"],qa["warnings"]))
        require(qa["same_render"] and qa["pages"]==len(qa["pngs"]), f"{lang} 逐页比较未通过")
        require(qa["pdf"]==digest(pdf), f"{lang} 复编后 PDF 变化")
        print(lang, qa["pages"], "页", qa["pdf"])
        files += [pdf,record]
    return set(files),labels


def proof(check):
    # 只针对本文的导入闭包验散列，不把其他项目的同名文件混进来。
    verify_roster.prepare()
    paths = verify_upper.gather(verify_upper.DEFAULT_ROOTS)
    names = [p.relative_to(ROOT).as_posix() for p in paths]
    print("Lean 源文件", len(paths), Counter(p.parent.name for p in paths))
    if check:
        report = read(PROOF)
        require("version 4.8.0," in report["lean"], report["lean"])
        require(report["targets"]==verify_upper.DEFAULT_ROOTS, "编译入口不一致")
        require(list(report["modules"])==names, "导入闭包或顺序有变化")
        core = read(CORE)
        require(report["targets"][:-1] == core["targets"], "主体和附录的编译入口不一致")
        require(list(core["modules"]) == names[:len(core["modules"])], "附录改变先前依赖顺序")
        for name,data in core["modules"].items():
            require(report["modules"][name] == data, f"正文和附录的编译记录不一致 {name}")
        found = set()
        count = 0
        for path,name in zip(paths,names):
            details = report["modules"][name]
            require(details["sha256"]==digest(path), f"编译后源码变化 {name}")
            require(details["axioms"], f"缺少公理记录 {name}")
            for theorem,axioms in details["axioms"].items():
                require(set(axioms)<=verify_upper.ALLOWED, (theorem,axioms))
                found.add(theorem)
                count += 1
        require(EXPORTS<=found, f"重点声明缺失 {sorted(EXPORTS-found)}")
        print("公理检查", count, "项，涉及", len(found), "个不同声明")
    return set(paths)


def numeric():
    raw = read(CODE/"payer-signed.json")
    require(raw["solvable"]==raw["tight_equal"]==181440 and raw["rejected_negative_cycles"]==7,
            "三阶数字华容道的计算结果与记录不符")
    cuts = read(CODE/"payer-cut.json")
    require([(r["n"],r["total"]) for r in cuts if "total" in r]==[(12,76),(16,112),(17,214)],
            "跨界表值不一致")
    rows = read(CODE/"payer-roster.json")
    require(len(rows)==11 and rows[0]["signed_exact_scaled"]==26 and
            rows[-1]["new_pattern_floor"]==11907, "单块模式表数量与示例不符")
    code = ("verify_roster.py","payer_roster.py","payer-roster.json","verify_upper.py","verify_minimal.py","verify_payer_search.py","payer_area.py",
            "payer_replay.py","payer_cut.py","payer_signed.py","payer-area.json","payer-example.json",
            "payer-replay.json","payer-cut.json","payer-signed.json")
    return {CODE/x for x in code}|{ROOT/"check"/"geodesics.py"}


def archive(files):
    # 固定文件次序与时间戳，保留相对路径，只写入白名单内的复核材料。
    members = sorted(files|{MANIFEST},key=lambda p:p.relative_to(ROOT).as_posix())
    body = {p.relative_to(ROOT).as_posix():p.read_bytes() for p in members}
    with ZipFile(ARCHIVE,"w",compression=ZIP_DEFLATED,compresslevel=9) as output:
        for name,data in body.items():
            entry = ZipInfo(name,(1980,1,1,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            output.writestr(entry,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(ARCHIVE) as test:
        require(test.namelist()==list(body) and test.testzip() is None,"压缩包文件列表或校验失败")
        for key,value in body.items():
            require(test.read(key)==value, f"包内文件变化 {key}")
    print(ARCHIVE.name,len(members),"项",digest(ARCHIVE))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sources",action="store_true",help="只查看源码和依赖，不要求已有编译或排版记录")
    ap.add_argument("--archive",action="store_true",help="写出依赖清单及本地复核压缩包")
    args = ap.parse_args()
    require(not (args.sources and args.archive), "打包时须核对全部记录")
    en,first = source("en",not args.sources)
    zh,second = source("zh",not args.sources)
    require(first==second, f"两篇标签次序不一致 {first} {second}")
    files = en|zh|proof(not args.sources)|numeric()
    if args.sources:
        return
    helpers = ("README.md","review.py","assemble.py","BUILD.md","STYLE-LICENSE","requirements.txt",
               "定理表.md","复核说明.md","附加文件清单.md")
    files |= {HOME/x for x in helpers}|{PROOF,CORE}
    rows = ["path\tbytes\tsha256"]
    for path in sorted(files,key=lambda p:p.relative_to(ROOT).as_posix()):
        name = path.relative_to(ROOT).as_posix()
        rows.append(f"{name}\t{path.stat().st_size}\t{digest(path)}")
    table = ("\n".join(rows)+"\n").encode()
    print(f"清单列出 {len(files)} 个输入与交付文件")
    if args.archive:
        MANIFEST.write_bytes(table)
        archive(files)
    else:
        require(MANIFEST.read_bytes()==table, "材料与既存清单不一致")


if __name__=="__main__":
    main()
