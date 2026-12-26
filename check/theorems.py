#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""逐项核查源码里明确写出的 theorem。只适用于这里的声明格式，不是通用 Lean 分析器。"""
from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
import time

import lean_verify as lv
from signatures import verify

ROOT=lv.ROOT
TABLE=ROOT/'checks/theorems.tsv'
JOINT=ROOT/'checks/joint.json'
PATTERN=re.compile(r'^(?:(@\[simp\]|private)\s+)?theorem\s+([^\s{:()\[\]]+)')
HEADER='file\tline\tvisibility\tname\taxioms'


def read(p):
    return json.loads(p.read_bytes())


def require(test, message):
    if not test:
        raise ValueError(message)


def declarations(info):
    """返回每个显式定理的源码定位与全名。遇到未知写法立即报错。"""
    rows={}
    total=0
    for mod,entry in info['modules'].items():
        p=lv.source(mod)
        blob=p.read_bytes()
        require(lv.digest(blob)==entry['sha256'] and p.relative_to(ROOT).as_posix()==entry['path'],mod)
        code=lv.code_only(blob.decode('utf-8-sig'))
        total+=len(re.findall(r'\btheorem\b',code))
        stack=[]
        for number,raw in enumerate(code.splitlines(),1):
            line=raw.strip()
            if not line:
                continue
            if line=='noncomputable section':
                line='section'
            if re.match(r'^(namespace|section|end)(?:\s|$)',line):
                cmd,*args=line.split()
                require(len(args)<=1,(mod,number,line))
                tag=args[0] if args else ''
                if cmd=='end':
                    require(stack and (not tag or stack[-1][1]==tag),(mod,number,line,stack))
                    stack.pop()
                else:
                    stack.append((cmd,tag))
            if not re.search(r'\btheorem\b',line):
                continue
            match=PATTERN.match(line)
            require(match and line.count('theorem')==1,(mod,number,line))
            short='.'.join([s for k,s in stack if k=='namespace']+[match[2]])
            priv=match[1]=='private'
            name=('_private.'+mod+'.0.' if priv else '')+short
            require(name not in rows,('重名',name))
            rows[name]=(entry['path'],number,'private' if priv else 'public',mod,short)
    require(total==len(rows),(total,len(rows)))
    return rows


def table(rows,records):
    require(rows.keys()==records.keys(),'显式定理与公理回执未一一对应')
    lines=[HEADER]
    for name,item in sorted(rows.items(),key=lambda pair:pair[1][:2]):
        p,line,mode,_,_=item
        deps=records[name]
        require(set(deps)<=lv.TRUSTED and deps==sorted(set(deps)),(name,deps))
        lines.append('\t'.join([p,str(line),mode,name,','.join(deps) or '-']))
    return '\n'.join(lines)+'\n'


def agree(report,baseline):
    """组名的列举顺序不同不影响证明，除此之外要求记录逐字段一致。"""
    for item in (report,baseline):
        require(len(set(item['targets']))==len(item['targets']),'有重复的目标组')
    require(sorted(report['targets'])==sorted(baseline['targets']),'复编目标不同')
    require(report.keys()==baseline.keys(),'记录字段不同')
    # 版本说明中平台字段和警告中的目录分隔符因操作系统而异。
    def normalize(d,key):
        item=d[key]
        if key=='lean':
            return re.sub(r'(version 4\.8\.0, )[^,]+(, commit )',r'\1PLATFORM\2',item)
        if key=='modules':
            return {n:{**a,'warnings':[w.replace('\\','/') for w in a['warnings']]} for n,a in item.items()}
        return item
    for key in report:
        if key!='targets':
            require(normalize(report,key)==normalize(baseline,key),'记录字段不同 '+key)


def crosscheck(rows,info,records):
    known=dict(info['axioms'])
    for group in info['printed'].values():
        for name,axioms in group.items():
            require(known.setdefault(name,axioms)==axioms,name)
    for name in known.keys() & records.keys():
        require(records[name]==known[name],name)
    pub=sum(row[2]=='public' for row in rows.values())
    require(set(records)==set(rows),'声明核对遗漏')
    print('Explicit theorem declarations / 源码显式定理',len(rows),
          'public',pub,'private',len(rows)-pub,flush=True)
    print('Overlap with earlier checks / 与既有记录重合',len(records.keys() & known.keys()),
          'union',len(records.keys() | known.keys()),flush=True)
    print('Axiom sets / 公理组合',sorted(Counter(tuple(d) for d in records.values()).items()),flush=True)


def receipts():
    """只从源码重建清单，并核对已保存的公理输出。此模式不重新运行 Lean。"""
    info=read(JOINT)
    rows=declarations(info)
    text=TABLE.read_bytes().decode('utf8')
    records={}
    for line in text.splitlines()[1:]:
        path,number,mode,name,ax=line.split('\t')
        require(name not in records,name)
        records[name]=[] if ax=='-' else ax.split(',')
    require(table(rows,records)==text,'源码位置、声明或表格格式发生变化')
    crosscheck(rows,info,records)
    return records


def evaluate(lean,cache,mod,src,names):
    env=dict(os.environ,LEAN_PATH=str(cache))
    env.pop('LEAN_SRC_PATH',None)
    with tempfile.TemporaryDirectory(prefix='print-axioms-') as tmp:
        target=Path(tmp)/Path(*mod.split('.')).with_suffix('.lean')
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(src)
        z=subprocess.run([lean,'-j1','-t0','--root=.',str(target.relative_to(tmp))],
                         env=env,cwd=tmp,text=True,encoding='utf8',
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if z.returncode:
        issues=[s for s in z.stdout.splitlines() if 'error:' in s or 'unknown' in s]
        raise RuntimeError((mod,issues[:10] or z.stdout[-1000:]))
    output=lv.AXIOM.findall(z.stdout)
    require([n for n,_ in output[-len(names):]]==names,(mod,'输出顺序或名称不一致'))
    values=lv.check_axioms(z.stdout,names)
    return {name:values[name] for name in names}


def inventory(lean,cache,manifest,info,jobs):
    rows=declarations(info)
    roots=sorted({m for group in manifest.values() for m in group['roots']})
    available=set(lv.gather(roots)[0])
    public=[]
    hidden=defaultdict(list)
    for name,row in sorted(rows.items()):
        if row[2]=='public':
            require(row[3] in available,(name,'不在共同导入环境中'))
            public.append(name)
        else:
            hidden[row[3]].append(name)

    def query(names):
        return ('\n'+'\n'.join('#print axioms '+rows[n][4] for n in names)+'\n').encode()

    batches=[]
    # 每个公开定理在导入所有主模块后，按全名查询。分批只为控制时间和内存。
    imports='\n'.join('import '+m for m in roots).encode()
    workers=min(6,jobs)
    for i in range(workers):
        section=public[i::workers]
        if section:
            batches.append(('AllDeclared'+str(i),imports+query(section),section))
    # 私有引理不能从别的文件按原名引用。复制原文件，仅在末尾加上查询，另在临时目录复编。
    for mod,names in sorted(hidden.items()):
        raw=lv.source(mod).read_bytes()
        require(lv.digest(raw)==info['modules'][mod]['sha256'],mod)
        batches.append((mod,raw+query(names),names))
    ans={}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for data in pool.map(lambda b:evaluate(lean,cache,*b),batches):
            require(ans.keys().isdisjoint(data),'重复回执')
            ans.update(data)
            print('Axiom reports / 已读回',len(ans),'/',len(rows),flush=True)
    crosscheck(rows,info,ans)
    return table(rows,ans)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--receipts',action='store_true',help='只比对声明表和既有记录')
    ap.add_argument('--lean',default=os.environ.get('LEAN','lean'))
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--report',type=Path,help='保存联合编译的 JSON 记录')
    ap.add_argument('--write-table',type=Path,help='另存新表，不覆盖已有文件')
    args=ap.parse_args()
    if args.receipts:
        receipts()
        print('Saved records only / 只核对了已有记录，未调用 Lean')
        return
    if args.jobs<1:
        ap.error('--jobs 应为正整数')
    loc=shutil.which(args.lean)
    if not loc:
        ap.error('请指定 Lean 4.8.0 可执行文件')
    lean=str(Path(loc).absolute())
    version=subprocess.check_output([lean,'--version'],encoding='utf8').strip()
    if 'version 4.8.0,' not in version:
        ap.error('请使用 Lean 4.8.0')
    manifest=read(ROOT/'check/targets.json')
    t=time.monotonic()
    print(version,flush=True)
    with tempfile.TemporaryDirectory(prefix='theorem-verify-') as temp:
        here=Path(temp)
        report=lv.build(here,lean,manifest,args.jobs)
        verify(lean,here,manifest,ROOT/'STATEMENTS.md')
        report.update(lean=version,trust=0,threads_per_module=1)
        agree(report,read(JOINT))
        fresh=inventory(lean,here,manifest,report,args.jobs)
    if args.write_table:
        with args.write_table.open('x',encoding='utf8',newline='\n') as f:
            f.write(fresh)
    if TABLE.is_file():
        require(fresh.encode()==TABLE.read_bytes(),'定理公理表与本次复编不符')
    elif not args.write_table:
        raise FileNotFoundError(TABLE)
    if args.report:
        args.report.write_text(json.dumps(report,sort_keys=True,indent=2,ensure_ascii=False)+'\n',
                               encoding='utf8',newline='\n')
    print('PASS',len(report['modules']),'modules,',len(report['axioms']),'selected,',
          len(fresh.splitlines())-1,'named theorems,',round(time.monotonic()-t,1),'s')


if __name__=='__main__':
    main()
