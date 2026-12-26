#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""独立复编三组补充，并把每条显式定理（含私有引理）的公理依赖同随附表逐项比较。"""
import argparse,os,shutil,subprocess,tempfile
import json
import lean_verify as lv
import theorems as th
from pathlib import Path

FOLDERS = ('size-floor','transfer-audit','exact-size/main')
# 两组独立编译均有名为 Reach 的模块，本次只从补充的目录解析该短名。
lv.DIRS += FOLDERS
lv.PREFER['Reach']='size-floor'
ROOT = lv.ROOT

def inputs():
    # 按报告中记录的文件内容定位模块，合并各次独立构建时使用过的目录。
    main = th.read(ROOT/'checks/joint.json')['modules']
    known = {item['path']:item['sha256'] for item in main.values()}
    extra = {}
    sel = {}
    sources = {}
    for rel in ('transfer-audit/reference.json','size-floor/reference.json','exact-size/checks/rebuild.json'):
        entry = th.read(ROOT/rel)
        th.require(entry['trust']==0 and 'version 4.8.0,' in entry['lean'],rel)
        for key, ax in entry['axioms'].items():
            th.require(set(ax)<=lv.TRUSTED and sel.setdefault(key,ax)==ax,key)
        for m,v in entry['modules'].items():
            here=lv.source(m)
            path=here.relative_to(ROOT).as_posix()
            sha=lv.digest(here.read_bytes())
            th.require(sha==v['sha256'],path)
            th.require(sources.setdefault(m,(sha,path))==(sha,path),m)
            if path in known:
                th.require(known[path]==sha,m)
                continue
            th.require(here.parent.relative_to(ROOT).as_posix() in FOLDERS,path)
            extra[m]={**v,'path':path}
    paths={v['path'] for v in main.values()} | {v['path'] for v in extra.values()}
    files={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')}
    th.require(paths==files,('Lean 文件与记录不吻合',sorted(paths^files)[:10]))
    th.require(len(paths)==len(main)+len(extra),'文件名重叠')
    manifest={'supplements':dict(roots=sorted(extra),theorems=sorted(sel))}
    info=dict(modules=extra,axioms=sel,printed={})
    return manifest,info,sources


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default=os.environ.get('LEAN','lean'))
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--write-table',type=Path,help='另存新表，拒绝覆盖现有文件')
    opt=ap.parse_args()
    if opt.jobs<1: ap.error('并发数必须为正数')
    loc=shutil.which(opt.lean)
    if not loc: ap.error('请指定 Lean 4.8.0 的可执行文件')
    lean=str(Path(loc).absolute())
    manifest,info,sources=inputs()
    with tempfile.TemporaryDirectory(prefix='additional-proofs-') as tmp:
        here=Path(tmp)
        ver=subprocess.check_output([lean,'--version'],cwd=here,encoding='utf-8').strip()
        th.require('version 4.8.0,' in ver,ver)
        report=lv.build(here,lean,manifest,opt.jobs)
        actual={m:(v['sha256'],v['path']) for m,v in report['modules'].items()}
        th.require(sources==actual,'导入模块与原有分组记录不一致')
        th.require(info['axioms']==report['axioms'],'指定声明的公理记录不一致')
        info['printed']=report['printed']
        fresh=th.inventory(lean,here,manifest,info,opt.jobs)
    if opt.write_table:
        with opt.write_table.open('xb') as f: f.write(fresh.encode())
    else:
        th.require((ROOT/'checks/supplements.tsv').read_bytes()==fresh.encode(),'与公理表不同')
    print('PASS',len(sources),'modules,',len(info['modules']),'additional sources,',
          len(fresh.splitlines())-1,'additional explicit theorems')

if __name__=='__main__':
    run()
