# SPDX-License-Identifier: MIT
"""核对两份论文的结构顺序、文献键、公式和有限图的底层数据。"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
ZENV={'zthm':'theorem','zlem':'lemma','zpro':'proposition','zcor':'corollary','zdef':'definition'}
LABEL_PAT=r'\\label\{([^}]+)\}'


def insist(ok,reason):
    if not ok:
        raise ValueError(reason)


def from_source(file):
    s=file.read_text(encoding='utf-8-sig')
    return s.split(r'\begin{document}',1)[1]


def forms(s):
    # 抹去说明文字，保留公式中的命令、参数和数字，另查纯文本中的标签与对应计数。
    seq=re.findall(r'\\\[([\s\S]*?)\\\]|\\begin\{equation\*?\}([\s\S]*?)\\end\{equation\*?\}',s)
    return [re.sub(r'\s+','',re.sub(r'\\text\{[^{}]*\}',r'\\text{}',a+b)).rstrip(".,，。") for a,b in seq]


def verify(path,figures):
    a,b=(from_source(path/x) for x in ('paper.tex','paper-zh.tex'))
    for z,e in ZENV.items():
        b=b.replace('{'+z+'}','{'+e+'}')
    checks={
        'labels':LABEL_PAT,
        'references':r'\\(?:ref|eqref|pageref)\{([^}]+)\}',
        'sections':r'\\((?:sub)*section|appendix)\b',
        'equations':r'\\(begin|end)\{([^}]+)\}',
        'citations':r'\\cite[tp]?(?:\[[^\]]*\])*\{([^}]+)\}',
    }
    results={}
    for key,pat in checks.items():
        l,r=(re.findall(pat,s) for s in (a,b))
        insist(l==r,(key,l,r))
        results[key]=l
    names=results['labels']
    insist(len(set(names))==len(names),'存在重复标签')
    insist(not(set(results['references'])-set(names)),'有悬空引用')
    bib=(path/'references.bib').read_text(encoding='utf-8-sig')
    refs=re.findall(r'@\w+\{([^,\s]+),',bib)
    used=set(i.strip() for group in results['citations'] for i in group.split(','))
    insist(len(refs)==len(set(refs)) and set(refs)==used,(refs,used))
    if figures:
        left,right=forms(a),forms(b)
        insist(len(left)==len(right),'公式组数不同')
        for i,(x,y) in enumerate(zip(left,right)):
            insist(x==y,(i,x,y))
        stats=json.loads((ROOT/'check'/'slide24.json').read_text(encoding='utf-8-sig'))
        for s in (a,b):
            digits=re.search(r'\\foreach \\x/\\y/\\z in \{(0/0/.*?)\}',s).group(1)
            data=[0]*25
            for triple in digits.split(','):
                x,y,z=map(int,triple.split('/'))
                data[5*y+x]=z
            insist(data==stats['start'],'图中数字和原始数据不一致')
            values=re.search(r'\\foreach \\x/\\y/\\z in \{(0/1/1,.*?)\}',s).group(1)
            triples=[tuple(map(int,t.split('/'))) for t in values.split(',')]
            insist(triples==list(zip(range(60),stats['widths'],stats['paths'])),'柱形图计数不符')
            insist(''.join(re.findall(r'\\texttt\{([UDLR]+)\}',s))==stats['solution'],'移动序列错误')
        print('formula groups',len(left),'figure checks passed')
    print({key:len(seq) for key,seq in results.items()})


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('paper',nargs='?',default='manuscript')
    args=ap.parse_args()
    verify(ROOT/args.paper,args.paper=='manuscript')

