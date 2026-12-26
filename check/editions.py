#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""双语校验。展开分章，核对标签、引用和文献。内容正确性须另由证明审查。"""
from collections import Counter
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]


def expand(path, seen=()):
    if not path.is_relative_to(ROOT) or path in seen:
        raise ValueError(path)
    def section(m):
        f = path.parent / m.group(1)
        return expand(f.with_suffix('.tex').resolve(), (*seen, path))
    data = path.read_text(encoding='utf-8-sig')
    data = re.sub(r'(?<!\\)%.*', '', data)
    return re.sub(r'\\input\{([^{}]+)\}', section, data)


def read(folder, stem):
    src = expand(folder / (stem+'.tex'))
    if r'\usepackage[preprint]{jmlr2e}' not in src:
        raise ValueError('请核查格式 '+stem)
    if re.findall(r'\\author\s*\{([^{}]*)\}',src)!=['']:
        raise ValueError('作者栏必须留空 '+stem)
    src = src.split(r'\begin{document}',1)[1]
    labels = re.findall(r'\\label\{([^}]+)\}',src)
    links = re.findall(r'\\(?:eqref|ref|pageref)\{([^}]+)\}',src)
    if len(set(labels))!=len(labels) or set(links)-set(labels):
        raise ValueError(('标签重复或未定义',stem,set(links)-set(labels)))
    cites = re.findall(r'\\(?:[a-zA-Z]*cite[a-zA-Z]*)(?:\[[^\]]*\])*\{([^}]+)\}',src)
    keys = [i.strip() for s in cites for i in s.split(',')]
    bib = (folder/'references.bib').read_text(encoding='utf-8-sig')
    items = re.findall(r'@\w+\{([^,\s]+),',bib)
    if len(items)!=len(set(items)) or set(items)!=set(keys):
        raise ValueError((stem,'书目和引文不一致',set(items)^set(keys)))
    return labels,Counter(links),Counter(keys)


def pair(folder):
    en,e,c = read(folder,'paper')
    zh,z,k = read(folder,'paper-zh')
    if en!=zh:
        raise ValueError((folder.name,'两版标签的内容或次序不同',set(en)^set(zh)))
    if c!=k:
        raise ValueError((folder.name,'引文差异',c-k,k-c))
    if e!=z:
        raise ValueError((folder.name,'交叉引用差异',e-z,z-e))
    print(folder.name,'labels',len(en),'references',sum(e.values()),sum(z.values()),
          'citations',sum(c.values()),'works',len(c))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('papers',nargs='+')
    for name in p.parse_args().papers:
        pair(ROOT/name)

