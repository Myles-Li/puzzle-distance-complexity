#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""逐一核对双语预印本的结构与指纹。需要 pypdf 和 pdfplumber。"""
import argparse, hashlib, json, logging, runpy
from pathlib import Path
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
DIRS = [
    'paper-size','paper-grid','paper-loop','paper-uncertain','manuscript',
    'paper-pdb','paper-excess','paper-passage','paper-basin','paper-temperature','paper-transport',
]
LOG=ROOT/'checks'/'pdf.json'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return p.read_text(encoding='utf-8-sig')


def inspect_pdf(path):
    report = {}
    p = PdfReader(path)
    meta = p.metadata or {}
    x = p.xmp_metadata
    if str(meta.get('/Author','')).strip() or (x and any(str(n).strip() for n in (x.dc_creator or []))):
        raise ValueError(f'{path.name} 意外的作者元数据')
    if not p.pages or not str(meta.get('/Title','')).strip():
        raise ValueError(f'{path.name} 请核对页数及元数据')
    report.update(pages=len(p.pages),title=str(meta.get('/Title')),sha256=digest(path))
    src=path.with_suffix('.tex')
    body=read(src)
    if r'\usepackage[preprint]{jmlr2e}' not in body:
        raise ValueError(f'{src} 请核对预印本样式')
    check=runpy.run_path(str(path.with_name('check_pdf.py')))['inspect']
    pages,fonts,issues=check(path)
    if issues or pages!=len(p.pages):
        raise ValueError((str(path),issues))
    report.update(direct_fonts=fonts,flags=issues,source_sha256=digest(src))
    return report


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--record',type=Path,help='将复核记录写到指定的新路径')
    args=ap.parse_args()
    logging.getLogger('pypdf').setLevel(logging.ERROR)
    logging.getLogger('pdfminer').setLevel(logging.ERROR)
    out={}
    for d in DIRS:
        for name in ('paper.pdf','paper-zh.pdf'):
            key=d+'/'+name
            a=out[key]=inspect_pdf(ROOT/key)
            print(key,a['pages'],a['title'],flush=True)
    print('All pages / 合计页数',sum(v['pages'] for v in out.values()))
    if args.record:
        with args.record.open('x',encoding='utf-8',newline='\n') as f:
            json.dump(out,f,ensure_ascii=False,indent=2)
            f.write('\n')
    elif out!=json.loads(read(LOG)):
        raise ValueError('本次核对结果与留存记录不一致')
    print('PASS',len(out),'PDFs')


if __name__=='__main__':
    main()
