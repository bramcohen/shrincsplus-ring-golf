"""Compress fixed-field tables. Arguments are private source, output, table suffixes."""
import collections
import hashlib
from pathlib import Path
import re
import sys


def compact(w,x):
    n=(x.bit_length()+w-1)//w
    z=pos=prev=0
    for i in range(n):
        v=(x>>(w*i))%(1<<w)
        tag=0 if v==0 else 1 if v==2**48 else 2 if v==prev else 3
        z|=tag<<pos
        pos+=2
        if tag==3:
            b=49 if w==49 else v.bit_length()
            if w!=49:
                assert b<256
                z|=b<<pos
                pos+=8
            z|=v<<pos
            pos+=b
        prev=v
    y=t=0
    s=z
    for i in range(n):
        k=s%4
        s>>=2
        if k<3:
            t=(0,2**48,t)[k]
        else:
            b=49
            if w!=49:
                b=s%256
                s>>=8
            t=s%(1<<b)
            s>>=b
        y+=t<<(w*i)
    assert y==x and s==0
    return min(f'0x{x:x}',f'(eval% ShrinkFieldTags2752.read {w} {n} 0x{z:x})',key=len)


src,out=map(Path,sys.argv[1:3])
out.mkdir(parents=True,exist_ok=True)
for key in sys.argv[3:]:
    old='Uniform2754'+('SmallBase' if key=='Base' else 'OutsideTriple'+key)
    new=old.replace('OutsideTriple','OutsideStored').replace('SmallBase','SmallSeed')
    w={'InteriorPacked':174,'Base':192}.get(key,49)
    raw=(src/(old+'.lean')).read_bytes()
    pattern=r'(?<==> )(0x[0-9a-f]+|[0-9]{12,})\b'
    hist=collections.Counter(re.findall(pattern,raw.decode()))
    assert hist
    defs=[]
    codes={}
    for num,count in hist.items():
        v=min(compact(w,int(num,0)),num,key=len)
        if count>1 and len(v)>90:
            name='reusedWord'+str(len(defs))
            defs.append(f'private def {name} : Nat := {v}\n')
            v=name
        codes[num]=v
    text='import ShrinkFieldTags2752\n'+re.sub(pattern,lambda m:codes[m[1]],raw.decode())
    text=text.replace('\ndef ','\n'+''.join(defs)+'def ',1)
    thms=re.findall(r'^(?:private )?theorem (\w+)',text,re.M)
    text=re.sub(r'^#print axioms .*\n','',text,flags=re.M)
    pos=text.rfind('\nend')
    if text[:pos].endswith('\nend'):
        pos-=4
    text=text[:pos]+'\n'+'\n'.join('#print axioms '+n for n in thms)+text[pos:]
    (out/(new+'.lean')).write_text(text)
    print(key,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),sum(hist.values()),len(thms))
    if key in ('OverlapUnits','InteriorPacked','Base'):
        ns=re.search(r'^namespace (\S+)',text,re.M)[1]
        stop,checks={'OverlapUnits':('def ix ',['indexRow','reprRow','costRow','nReps','billRow','cents']),
            'InteriorPacked':('def packedPaths ',['packedLookup']),'Base':('def low ',['data'])}[key]
        audit=f'import {old}\n'+text.split(stop)[0].replace('namespace '+ns+'\n','namespace '+ns+'.Trial\n')
        audit+='set_option maxHeartbeats 90000000\nset_option maxRecDepth 60000\n'
        for x in checks:
            audit+=f'theorem same_{x} : {x} = _root_.{ns}.{x} := rfl\n#print axioms same_{x}\n'
        if 'noncomputable section' in audit:
            audit+='end\n'
        audit+='end '+ns+'.Trial\n'
        (out/('ShrinkTags'+key+'2752.lean')).write_text(audit)
