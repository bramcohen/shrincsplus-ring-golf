"""Split the five original modules. Pass output directory and cell tags, or all."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys

base='9b5586cc323edc13f7acf9ece4db75b94dcc9767'
prefix='Uniform2752FinalPProduct'
ns='Uniform2754.ChainDetailed.Product'
out=Path(sys.argv[1])
out.mkdir(exist_ok=True,parents=True)
want=set(sys.argv[2:])
outputs={}
seen=set()
def save(name,text):
    assert name not in outputs
    outputs[name]=text.encode()
    (out/(name+'.lean')).write_bytes(outputs[name])

def emit(name,deps,body):
    imports=''.join('import '+m+'\n' for m in deps)
    header=raw[raw.index('set_option autoImplicit'):raw.index('/-- 244-bit')]
    # Each theorem has a report in its defining module.
    body=re.sub(r'^#print axioms .*\n','',body,flags=re.M)
    names=re.findall(r'^(?:private )?theorem (\w+)',body,re.M)
    reports=''.join('#print axioms '+t+'\n' for t in names)
    save(name,imports+'\n'+header+body.strip()+'\n\n'+reports+'end '+ns+'\n')

def cut(b,statement):
    if q<18:
        return statement
    # Smallest slices where the selector matrix is largest.
    cuts=[2,5,9,15,q+1]
    p=f'checkRowStep fullLow {u} {b} {q} (valT_{tag} {b}) (valT_{tag} {b+1})'
    key=f'part{b}_{tag}'
    text=f'private def {key} := {p}\n'
    proofs=[]
    lo=0
    for hi in cuts:
        lemma=key+'at'+str(lo)
        text+=f'private theorem {lemma} : CellCommon.checkRange {lo} {hi} {key} = true := by decide +kernel\n'
        proofs.append(lemma)
        lo=hi
    assert statement.endswith(':= by\n  decide +kernel')
    return text+statement.split(':= by')[0]+f""":=
  scalarAllOfRange (p := {key}) (n := {q+1})
    (CellCommon.checkRange_of_cuts (p := {key}) {cuts} 0 (by decide)
      ⟨{', '.join(proofs)}, trivial⟩)"""

for group in 'ABCDE':
    old=prefix+'ScalarCells'+group
    raw=subprocess.check_output(['git','show',base+':src/'+old+'.lean'],text=True)
    cells=raw.rsplit('end '+ns,1)[0].split('/-- 244-bit')[1:]
    assert len(cells)==8
    imports=[]
    for body in cells:
        tag=re.search(r'def valT_(\d+_\d+)',body)[1]
        if tag not in want and 'all' not in want:continue
        seen.add(tag)
        q,u=map(int,tag.split('_'))
        name='ProductScalar'+tag+'Cuts2752'
        imports.append('import '+name+'\n')
        deps=['ProductCuts2752',prefix+'FullLowV2']
        cell=prefix+'Cell'+tag+'Defs'
        table,rest=('/-- 244-bit'+body).split('theorem seed_ok_',1)
        seed,rest=('theorem seed_ok_'+rest).split('theorem blk0_ok_',1)
        checks,tail=('theorem blk0_ok_'+rest).split('theorem blk_all_ok_',1)
        tail='theorem blk_all_ok_'+tail
        statements=re.split(r'(?=^theorem blk\d+_ok_)',checks,flags=re.M)[1:]
        assert len(statements)==11
        parts=[cut(b,s.strip())+'\n' for b,s in enumerate(statements)]
        if q>=22:
            emit(name+'Table',deps,table+seed)
            blocks=[]
            for start,stop in [(0,4),(4,8),(8,11)]:
                sub=name+'B'+str(start)
                emit(sub,[name+'Table'],'\n'.join(parts[start:stop]))
                blocks.append(sub)
            emit(name,blocks+[cell],tail)
        else:
            emit(name,deps+[cell],table+seed+'\n'.join(parts)+'\n'+tail)
    if 'all' in want:
        save(old,''.join(imports))
assert len(seen)==40 if 'all' in want else seen==want
h=hashlib.sha256()
for name,content in sorted(outputs.items()):
    h.update(name.encode()+b'\0'+content)
print(len(seen),len(outputs),sum(x.count(b'#print axioms') for x in outputs.values()),h.hexdigest())
