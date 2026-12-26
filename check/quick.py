#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""从任意目录启动轻量复核。完整的 Lean 重新证明是独立步骤。"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPORTS = ["unified1","steer1","example1","replay1","auxiliary1"]
BASE = [
    ["check/editions.py","paper-size","paper-grid","paper-loop","paper-uncertain","manuscript","paper-pdb","paper-excess","paper-passage","paper-basin","paper-temperature","paper-transport"],
    ["check/pair.py"],
    ["check/slide24.py"],
    ["check/four_boards.py"],
    ["check/segments.py"],
    ["check/steer.py"],
    ["check/loop_tables.py"],
    ["check/heat.py"],
    ["loop/verify_paper.py"],
    ["sparse/cube_projection.py"],
    ["check/evidence.py"],
]
EXTRA = [
    ["check/geodesics.py"],
    ["check/geodesics.py","--kick"],
    ["check/pair.py","paper-grid"],
    ["check/pair.py","paper-loop"],
    ["slider/window_check.py"],
    ["slider/duo_check.py"],
    ["slider/census_check.py"],
    ["paper-pdb/assemble.py","--sources"],
    ["certificate/payer_roster.py","--check","certificate/payer-roster.json"],
    ["reduction/check_hamming.py","--unrestricted","--list"],
    ["reduction/check_hamming.py","--weights","--list"],
    ["reduction/check_hamming.py","--passage","--list"],
    ["reduction/check_hamming.py","--twin","--list"],
    ["landscape/check_tiny.py"],
    ["landscape/check_atlas.py"],
    ["landscape/check_discount.py"],
    ["models/verify_excess.py","--sources"],
    ["loop/priority_modes.py"],
]


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    return json.loads((ROOT/path).read_text(encoding='utf-8-sig'))


def digest(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


def fingerprints():
    # 研究目录可能尚无发布清单。独立包中清单不含它本身。
    listing = ROOT/'MANIFEST.sha256'
    if listing.is_file():
        seen=set()
        for row in listing.read_text(encoding='utf-8').splitlines():
            value,file=row.split('  ',1)
            require(file not in seen and (ROOT/file).resolve().is_relative_to(ROOT),file)
            require(digest(file)==value,file)
            seen.add(file)
        print('Package / 整包 SHA-256',len(seen))
    else:
        print('No package manifest. Checking proof sources against the reports.')
    ts = read('check/targets.json')
    checked,decls,names={},{},set()
    for stem in REPORTS:
        report=read('checks/'+stem+'.json')
        require(report['trust']==0 and 'version 4.8.0,' in report['lean'],stem)
        for key in report['targets']:
            names.add(key)
            require(set(ts[key]['theorems'])<=report['axioms'].keys(),key)
            require(set(ts[key]['roots']+ts[key].get('standalone',[]))<=report['modules'].keys(),key)
        for name,m in report['modules'].items():
            require(set(m['imports'])<=report['modules'].keys(),name)
            if name in checked:
                require(checked[name]==m,name)
            else:
                require(digest(m['path'])==m['sha256'],name)
                checked[name]=m
        for name,axioms in report['axioms'].items():
            require(set(axioms)<={'Classical.choice','propext','Quot.sound'},name)
            require(decls.setdefault(name,axioms)==axioms,name)
    require(names==set(ts),'原始记录未覆盖全部目标或有多余目标')
    require({x for t in ts.values() for x in t['theorems']}==set(decls),'声明不吻合')
    if (ROOT/'checks/joint.json').is_file():
        # 逐项比较五份分组回执与独立合并复编，含来源文件路径与局部公理。
        report=read('checks/joint.json')
        require(report['trust']==0 and 'version 4.8.0,' in report['lean'],'联合环境')
        require(set(report['targets'])==names and len(report['targets'])==len(names),'联合目标')
        require(report['modules']==checked and report['axioms']==decls,'联合复编')
        local=set()
        for key,group in report['printed'].items():
            require(key in checked,key)
            for theorem,axioms in group.items():
                require(set(axioms)<={'Classical.choice','propext','Quot.sound'},theorem)
                if theorem in decls:
                    require(set(decls[theorem])==set(axioms),theorem)
                local.add(theorem)
        print('Joint run / 合并复编',len(local|set(decls)),'distinct names with axiom reports')
    if (ROOT/'checks/theorems.tsv').is_file():
        from theorems import receipts, agree
        agree(read('checks/second.json'),read('checks/joint.json'))
        receipts()
    if (ROOT/'checks/pdf.json').is_file():
        papers=read('checks/pdf.json')
        for name,a in papers.items():
            require(a['pages']>0 and a['title'] and a['sha256']==digest(name),name)
            require(not a['flags'] and a['source_sha256']==digest(name[:-4]+'.tex'),name)
        print('PDF fingerprints / 论文',len(papers),'files,',sum(a['pages'] for a in papers.values()),'pages')
    print('Receipts / 记录核对',len(names),'targets,',len(checked),'Lean modules,',len(decls),'selected declarations')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true',help='追加更多有限例子、导入清点和小规模构造')
    ap.add_argument('--receipts',action='store_true',help='只查指纹、依赖和公理记录')
    opt=ap.parse_args()
    fingerprints()
    if opt.receipts:
        return
    commands=BASE+(EXTRA if opt.full else [])
    for cmd in commands:
        child=subprocess.run([sys.executable,'-B','-X','utf8',*cmd],cwd=ROOT,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        if child.returncode:
            print(child.stdout)
            child.check_returncode()
        lines=child.stdout.strip().splitlines()
        if cmd[0] in ('check/slide24.py','check/four_boards.py','check/segments.py'):
            print(child.stdout.strip()[:600])
        else:
            print('PASS',' '.join(cmd),'|',lines[-1][:150] if lines else '',flush=True)
    print('PASS',len(commands),'checks. Lean compilation is separate. 以上核验不替代 Lean 从源码编译。')


if __name__=='__main__':
    main()
