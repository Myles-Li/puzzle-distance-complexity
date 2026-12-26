# SPDX-License-Identifier: MIT
"""复核过边多数、曼哈顿余量、模式计价和局部极小谷所附的记录、表格与证明来源。"""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import tempfile

root=Path.cwd().resolve()


def read(path):
    return Path(path).read_text('utf-8-sig')


def archived(base):
    os.chdir(base)
    try:
        ps=runpy.run_path('paper-passage/verify.py')
        for op in ('door','truth','arithmetic','margin'):ps[op]()
        assert ps['structure']('paper')==ps['structure']('paper-zh')
        for mode,details in ps['RECEIPTS'].items(): ps['fingerprint'](mode,*details)
        px=runpy.run_path('paper-excess/verify.py')
        assert px['structure']('paper')==px['structure']('paper-zh')
        print('excess arithmetic',px['scenarios'](),px['pairs']())
        pd=runpy.run_path('paper-pdb/assemble.py')
        pd['proof'](True)
        pd['numeric']()
        en,first=pd['source']('en',False)
        zh,second=pd['source']('zh',False)
        assert first==second
        style='a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3'
        for items,stamp,title in ((en,'en','paper.pdf'),(zh,'zh','paper-zh.pdf')):
            review=json.loads(read('paper-pdb/review-'+stamp+'.json'))
            assert review['sources']=={p.name:style if p.name=='jmlr2e.sty' else pd['digest'](p) for p in items}
            assert not review['errors'] and not review['warnings'] and review['same_render'] and review['pages']==len(review['pngs'])
            assert review['pdf']==pd['digest'](Path('paper-pdb')/title)
            print('PDB review',stamp,review['pages'])
        # 本稿历史清单的样式列为外部预置输入，不写入复核副本。
        table=read('paper-pdb/依赖清单.tsv').splitlines()[1:]
        for row in table:
            rel,size,digest=row.split('\t')
            if rel.endswith('.sty'):
                assert digest==style
                if Path(rel).is_file():
                    assert pd['digest'](Path(rel))==style
                continue
            p=Path(rel)
            assert str(p.stat().st_size)==size and pd['digest'](p)==digest,rel
        assert len(table)==275
        print('PDB manifest',len(table)-1,'included, 1 external')
        ls=runpy.run_path('landscape/verify_search.py')
        with tempfile.TemporaryDirectory(prefix='supplement-proof-') as d:
            for mod in [['TinySolutions'],['TinySolutions','TinyDiscount','TinyRegimes']]:
                index=ls['take'](mod,Path(d))
                print('basin inventory',mod,len(index))
        hs={}
        for f in Path('loop').glob('mdf*check.txt'):
            body=read(f)
            assert 'PASS' in body
            for a,d in re.findall(r'(?m)^(\S+)  SHA256=([a-fA-F0-9]{64})',body):
                if a not in hs:hs[a]=pd['digest'](Path(a))
                assert hs[a]==d,(a,f)
            if 'replay-check' in f.name:
                cases=[json.loads(t) for t in body.splitlines() if t.startswith('{')]
                expected=json.loads(read(str(f).replace('check.txt','table.json')))
                assert cases==expected
                for i,c in enumerate(cases):
                    assert c['case']==i and c['backup']==c['M']+2 and all(v==c['M'] for v in c.get('tight',c.get('strict')))
                    assert c['L']==3*c['T']+2*c['C']+1
                print('MDF table',f,len(cases))
        print('MDF log targets',len(hs))
        md=runpy.run_path('loop/verify_mdf.py')
        def trace(x,done):
            if x=='Init' or x in done:return
            src=[p for p in (Path(d,x+'.lean') for d in ['loop','shared','diameter','proof','models','certificate','reduction','formal','landscape','audit','slider','.']) if p.is_file()]
            if x=='Projection':src=[Path('models/Projection.lean')]
            assert len(src)==1,(x,src)
            s=read(src[0])
            done.add(x)
            for j in md['IMPORT'].findall(s): trace(j,done)
        for name in ['MDFReplay','MDFPriorityRender','MDFBonusRender']:
            done=set()
            for starter in ['MDFExamples',name]+(['MDFGrid'] if name=='MDFReplay' else []):trace(starter,done)
            print(name,'closure via verify_mdf',len(done))
        other=0
        for line in read('paper-excess/source-check.txt').splitlines():
            m=re.fullmatch(r'([0-9a-f]{64})  (\S+[.]lean)',line)
            if m:
                assert hashlib.sha256(Path(m[2]).read_bytes()).hexdigest()==m[1],m[2]
                other+=1
        assert other==422,other
        print('Excess sources',other)
    finally:
        os.chdir(root)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('复核时请保留 Python 断言。')
    archived(Path(__file__).resolve().parents[1])
    print('Evidence PASS. No compilation or downloads.')

