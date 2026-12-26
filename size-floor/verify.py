#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""在空目录复编最坏距离判据、半转下界及固定表覆盖下界。独立包用 sources/，合并包从项目根目录复用原有模块。"""
import argparse,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path

D=Path(__file__).resolve().parent
ROOT=D/'sources' if (D/'sources').is_dir() else D.parent
def within(base,rel):
    p=(base/rel).resolve()
    if not p.is_relative_to(base): raise ValueError(rel)
    return p
def checked(p,h):
    raw=p.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=h: raise ValueError('文件指纹不符 '+str(p))
    return raw
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--lean',default=os.environ.get('LEAN','lean'))
    ap.add_argument('--report',type=Path)
    opt=ap.parse_args()
    if opt.jobs<1: ap.error('并发数必须大于零')
    if opt.report and opt.report.exists(): ap.error('请为本轮复核另选一个新文件名')
    if Path(opt.lean).is_file(): opt.lean=str(Path(opt.lean).resolve())
    manifest=D/'MANIFEST.sha256'
    if manifest.exists():
        seen=set()
        for line in manifest.read_text('utf-8').splitlines():
            h,p=line.split('  ',1)
            if p in seen: raise ValueError('重复文件名 '+p)
            seen.add(p)
            checked(within(D,p),h)
        print('Checked manifest / 已核对文件',len(seen))
    data=json.loads((D/'inputs.json').read_bytes())
    with tempfile.TemporaryDirectory(prefix='size-floor-') as tmp:
        root=Path(tmp).resolve()
        expected={}
        for base,cat in [(ROOT,'dependencies'),(D,'sources')]:
            for name,h in data[cat].items():
                p=within(root,name)
                p.parent.mkdir(parents=True,exist_ok=True)
                if p.exists(): raise ValueError(name)
                p.write_bytes(checked(within(base,name),h))
                if name.endswith('.lean'): expected[name]=h
        target={'floor':{'roots':data['roots'],'theorems':data['names']}}
        (root/'check/targets.json').write_text(json.dumps(target),encoding='utf-8')
        # 复用主体核验器。其内部会再次新建隔离目录，以零信任级别编译每份源码。
        cmd=[sys.executable,'-B','-X','utf8','check/lean_verify.py','--jobs',str(opt.jobs),
             '--lean',opt.lean,'--report','checked.json']
        subprocess.run(cmd,cwd=root,check=True)
        blob=(root/'checked.json').read_bytes()
    result=json.loads(blob)
    actual={v['path']:v['sha256'] for v in result['modules'].values()}
    if expected!=actual or result['trust']!=0 or set(result['axioms'])!=set(data['names']):
        raise ValueError('实际检查的模块、声明或信任级别与记录不同')
    ref=D/'reference.json'
    if ref.is_file():
        previous=json.loads(ref.read_bytes())
        for k in ('modules','targets','axioms','printed','threads_per_module','trust'):
            if previous[k]!=result[k]: raise ValueError('回执与记录不同 '+k)
        print('Independent comparison passed / 复编结果与随附记录一致')
    if opt.report:
        with opt.report.open('xb') as f: f.write(blob)
    print('PASS',len(actual),'modules,',len(data['names']),'checked results')
if __name__=='__main__': main()
