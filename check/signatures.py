#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""在已复编的目录中打印正式声明，方便按任务查看全部前提。只读取该目录中的模块。"""
from pathlib import Path
import os,re,subprocess,tempfile
from collections import defaultdict

def inspect(lean,tmp,manifest):
    # 一个文件中所有声明均来自完全相同的环境。先核对名称，再读该名称的显示类型。
    roots=sorted({m for item in manifest.values() for m in item['roots']})
    names=sorted({m for item in manifest.values() for m in item['theorems']})
    commands=[f'import {m}' for m in roots]
    commands+=['set_option pp.proofs false','set_option pp.fullNames true']
    for name in names:
        commands.append('#check @'+name)
    env=dict(os.environ,LEAN_PATH=str(tmp))
    env.pop('LEAN_SRC_PATH',None)
    with tempfile.TemporaryDirectory(prefix='read-types-') as output:
        src=Path(output)/'ShowTypes.lean'
        src.write_text('\n'.join(commands)+'\n',encoding='utf8')
        ans=subprocess.run([lean,'-j1','-t0','--root=.','ShowTypes.lean'],cwd=output,env=env,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,encoding='utf-8')
    if ans.returncode:
        raise RuntimeError(ans.stdout[-2000:])
    marks=list(re.finditer(r"(?m)^@?([A-Za-z0-9_'.]+) :",ans.stdout))
    if [m.group(1) for m in marks]!=names:
        raise ValueError(('声明打印顺序或数量异常',len(names),len(marks),set(names)-{m.group(1) for m in marks}))
    types={}
    for i,mark in enumerate(marks):
        name=mark.group(1)
        last=marks[i+1].start() if i+1<len(marks) else len(ans.stdout)
        ty=ans.stdout[mark.start():last].strip()
        if not ty.lstrip('@').startswith(name+' ') or 'error:' in ty or 'warning:' in ty:
            raise ValueError(('类型与名称不一致',name,ty[:160]))
        types[name]=ty
    return types


def render(manifest,types):
    groups=defaultdict(list)
    for group in sorted(manifest):
        for name in manifest[group]['theorems']:
            groups[name].append(group)
    out=['# Lean statements · 正式声明','',
         '[Proof map · 证明索引](PROOFS.md) · [Targets · 复编目标](check/targets.json)','',
         'These are the displayed types printed by Lean 4.8.0 with '+chr(96)+'#check @name'+chr(96)+'. Implicit arguments are shown. Dots may hide proof terms. See the definitions and the source for the full statement. The full build compares the text below with a new printout.','',
         '以下由 Lean 4.8.0 直接读出。每个名字只列一次。隐式参数展开，省略号可以隐藏证明项。定义的含义和完整依赖须查源码。全量复编时会重新打印并比对全文。','',
         f'{len(types)} names · {len(manifest)} groups / {len(types)} 个名称 · {len(manifest)} 组','']
    entries=defaultdict(list)
    for name in sorted(types):
        entries[groups[name][0]].append(name)
    out+=[' · '.join(f'[{key}](#{key})' for key in sorted(entries)),'']
    for group in sorted(entries):
        out+=['## '+group,'']
        for name in entries[group]:
            out+=['### '+name,'']
            if len(groups[name])>1:
                out+=['Also in / 其他分组　'+' · '.join(groups[name][1:]),'']
            out+=['~~~lean',types[name],'~~~','']
    return '\n'.join(out)


def verify(lean,tmp,manifest,target):
    data=inspect(lean,tmp,manifest)
    fresh=render(manifest,data)
    if fresh!=target.read_text(encoding='utf-8'):
        raise ValueError('声明显示类型有变化，请核对声明、工具链和项目版本。')
    print('PASS formal statements / 正式声明全文核对',len(data),flush=True)
