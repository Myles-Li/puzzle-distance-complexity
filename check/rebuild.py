#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""逐篇离线复编并比较 PDF 原始字节。只向临时目录写入，不覆盖已有文件。"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import logging
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
STYLE = 'a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3'


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rebuild(item, style):
    name, ref = item
    pdf = ROOT/name
    if sha(pdf) != ref['sha256'] or sha(pdf.with_suffix('.tex')) != ref['source_sha256']:
        raise ValueError('源文件或 PDF 与记录不符 '+name)
    # 解压后的文件时间会变化。使用原 PDF 的生成时间恢复 Tectonic 写入的时间戳。
    epoch = int(PdfReader(pdf).metadata.creation_date.timestamp())
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(epoch))
    with tempfile.TemporaryDirectory(prefix='proof-pdf-') as d:
        work = Path(d)
        for pattern in ('*.tex','references.bib','build.py'):
            for p in pdf.parent.glob(pattern):
                shutil.copyfile(p, work/p.name)
        shutil.copyfile(style, work/'jmlr2e.sty')
        cmd = [sys.executable,'-B','-X','utf8','build.py',pdf.stem+'.tex','--cached']
        z = subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                           text=True,encoding='utf8',errors='replace')
        if z.returncode:
            raise RuntimeError(name+'\n'+z.stdout[-2800:])
        new = work/pdf.name
        if new.read_bytes()!=pdf.read_bytes():
            raise ValueError((name,'重新编译的 PDF 与原件有差异，请检查工具链、字体与缓存',
                              sha(new),ref['sha256']))
        return name,epoch,sha(new)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--style',type=Path,required=True,help='按 BUILD.md 取得的官方 jmlr2e.sty')
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('papers',nargs='*',help='仅检查指定的论文目录，不填时检查所有论文')
    args = ap.parse_args()
    logging.getLogger('pypdf').setLevel(logging.ERROR)
    style = args.style.resolve(strict=True)
    if sha(style)!=STYLE:
        ap.error('请核对官方样式的版本与换行符')
    if args.jobs<1:
        ap.error('--jobs 不能小于 1')
    records = json.loads((ROOT/'checks/pdf.json').read_bytes())
    papers = records
    folders = {name.split('/')[0] for name in papers}
    selected = set(args.papers) if args.papers else folders
    if selected-folders or not selected:
        ap.error('论文目录不在检查范围内')
    items = [(name,r) for name,r in papers.items() if name.split('/')[0] in selected]
    if len(items)!=2*len(selected):
        raise ValueError('每篇论文应有两份 PDF 记录')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name,epoch,key in pool.map(lambda item:rebuild(item,style),items):
            print('MATCH',name,epoch,key,flush=True)
    print('Byte-for-byte identical / 逐字节相同',len(items))


if __name__=='__main__':
    main()
