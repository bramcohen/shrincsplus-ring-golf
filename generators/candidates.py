"""Check the two named specifications before generating tables or comparing prices."""
from pathlib import Path
import json, math, hashlib
from itertools import product
root=Path(__file__).resolve().parent
files={'Split13':'GuardBudget.json','Uniform12':'UniformSum.json'}
def validate(name,c):
    assert (c['A'],c['T'],c['K'],c['salt'])==(131,108098,4002,92)
    assert c['top'][:2]==[[7]*4,8] and c['second'][:2]==[[6]*4,9]
    split=name=='Split13'
    assert c['middle']==[[8,13 if split else 12,1445]]*6+[[7,12,2025]]*3
    assert c['guard'][0]==([10,12,20,20] if split else [11,13,22,22])
    assert c['hypertree']==([434,396] if split else [435,396])*2
    assert c['reserve']==(10352 if split else 5352)
    a,b,d,t=c['guard'][0]
    for caps,total,weights in (c['top'],c['second'],([a,b,d],t,c['guard'][1])):
        assert sum(weights)==255 and all(type(x)==int and x>=0 for x in weights)
        assert len(weights)==sum(sum(x)==total for x in product(*(range(k+1) for k in caps)))
    assert math.prod(r for cap,total,r in c['middle'])==255**12
    ds=c['top'][0]+c['second'][0]+[k for cap,total,r in c['middle'] for k in [cap]*4]
    assert len(ds)==44
    builds=[2*u-2+sum(min(2049,u<<i)*(x+1)for i,x in enumerate(ds,1))+2049*(a+b+d+3)for u in (16,32,64)]
    assert builds==c['build']
    calls=2+41+37+sum(4*(cap+1)+total for cap,total,r in c['middle'])+a+b+t+4+37+4+sum(c['hypertree'])+4+2
    assert calls==4121*2755//5024==2259
    print(name,'modeled verify',calls,'builds',builds,'reserve',c['reserve'])
if __name__=='__main__':
    specs=[]
    for name,f in files.items():
        data=(root/f).read_bytes()
        assert hashlib.sha256(data).hexdigest()==json.loads((root/"candidate_hashes.json").read_text())[name]
        c=json.loads(data)
        validate(name,c)
        specs.append(c)
    assert {k for k in set(specs[0])|set(specs[1])if specs[0].get(k)!=specs[1].get(k)}=={'guard','middle','hypertree','reserve','build'}
