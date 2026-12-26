#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""复编上帝之数归约的补充证明。只需 Python 3.11、Lean 4.8.0 和随附源文件。"""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ORIGINAL=HERE/'sources' if (HERE/'sources').is_dir() else HERE.parent

def checked(path, expected):
    raw=path.read_bytes()
    if sha256(raw).hexdigest()!=expected:
        raise ValueError(f'内容与记录不一致 / Changed file {path}')
    return raw

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default=os.environ.get('LEAN','lean'))
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--report',type=Path,help='另存本次结果，指定一个新文件名')
    opt=parser.parse_args()
    if opt.jobs<1:
        parser.error('并发数至少为一')
    if opt.report and opt.report.exists():
        parser.error('记录已存在，请另选文件名')
    # 独立包额外核准说明、源码和记录的指纹。
    manifest=HERE/'MANIFEST.sha256'
    if manifest.exists():
        seen=set()
        for line in manifest.read_text(encoding='utf8').splitlines():
            value,name=line.split('  ',1)
            if not (HERE/name).resolve().is_relative_to(HERE) or name in seen:
                raise ValueError(name)
            seen.add(name)
            checked(HERE/name,value)
        print('Manifest / 文件核对',len(seen),flush=True)
    info=json.loads((HERE/'inputs.json').read_bytes())
    raw=checked(HERE/'TransferAudit.lean',info['source'])
    names=re.findall(r'^#print axioms (TransferAudit\.\w+)$',raw.decode('utf8'),re.M)
    decls=['TransferAudit.'+s for s in re.findall(r'^theorem (\w+)',raw.decode('utf8'),re.M)]
    if names!=info['names'] or names!=decls or len(set(names))!=16:
        raise ValueError('显式定理或公理查询清单与源码不匹配')
    with tempfile.TemporaryDirectory(prefix='transfer-audit-') as tmp:
        root=Path(tmp).resolve()
        for name,value in info['dependencies'].items():
            if not (root/name).resolve().is_relative_to(root):
                raise ValueError(name)
            (root/name).parent.mkdir(exist_ok=True,parents=True)
            (root/name).write_bytes(checked(ORIGINAL/name,value))
        (root/'TransferAudit.lean').write_bytes(raw)
        target={'transfer':dict(roots=['TransferAudit'],theorems=names)}
        (root/'check/targets.json').write_text(json.dumps(target),encoding='utf8')
        # 调用与总包完全一致的核验器。程序内部再次建立空目录，忽略预编译缓存。
        cmd=[sys.executable,'-B','-X','utf8','check/lean_verify.py','--jobs',str(opt.jobs),
             '--lean',opt.lean,'--report','rerun.json']
        subprocess.run(cmd,cwd=root,check=True)
        blob=(root/'rerun.json').read_bytes()
        got=json.loads(blob)
    expected={p:h for p,h in info['dependencies'].items() if p.endswith('.lean')}
    expected['TransferAudit.lean']=info['source']
    if {d['path']:d['sha256'] for d in got['modules'].values()}!=expected or got['trust']!=0:
        raise ValueError('实际编译的文件集合或信任级别不同')
    if set(got['axioms'])!=set(names) or got['printed']['TransferAudit']!=got['axioms']:
        raise ValueError('两处公理查询的结果不一致')
    ref=HERE/'reference.json'
    if ref.is_file():
        previous=json.loads(ref.read_bytes())
        for key in ['modules','axioms','printed','targets','trust','threads_per_module']:
            def norm(report):
                if key!='modules':
                    return report[key]
                return {k:{**v,'warnings':[s.replace(chr(92),'/') for s in v['warnings']]} for k,v in report[key].items()}
            if norm(previous)!=norm(got):
                raise ValueError('与前一轮结果不符 '+key)
        print('PASS independent receipt comparison / 与前一轮回执完全一致')
    if opt.report:
        with opt.report.open('xb') as f:
            f.write(blob)
    print('PASS',len(expected),'modules,',len(names),'supplementary theorems')

if __name__=='__main__':
    main()

