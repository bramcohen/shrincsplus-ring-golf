"""Restrict the W21.71 arithmetic replay to the forty Product cells."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderCenter2752 import base,table

expected=[
    "b2f8b86827aa6118bf3cad36bbcf8b7d524fd1c478aff01edb95515bef401591",
    "f20c0212a41e1fd012feaef80e20ed0ec39e7e494d3c04c59fd2b0d32c07fc07",
    "e90e1b44702b43db76408e652269bdfd1a1cdcc9916f2c0c59f790f9d20bf096",
    "11ddb8328566dffdd94abe51e36a3f875249750148468cf1071311987fb2769b",
    "49d66ae4236ff0559db41eee8ac67097671ed08adcb2897063b88e570009689c",
    "35b41942210285ea33f4f8ecc1334d082659d6ec908cf9d0fba6eb53f93f3e37",
]

for sh,(b,start) in enumerate([(0,4),(1,3),(1,2),(1,1),(2,0),(8,0)]):
    if sh == 3:
        continue
    cap = 26 if sh == 2 else 27
    kept = sha256()
    data=table(b,start)
    groups=defaultdict(list)
    for key,v in data.items():
        x,y=divmod(key,1<<36)
        outer,inner=(x,y) if sh<=3 else (y,x)
        groups[outer].append((v,base(inner)))
    counts=Counter()
    digest=sha256()
    for t in range(29):
        current=[]
        for outer,terms in groups.items():
            h=sum(v*y**t for v,y in terms)
            if h:
                current.append((outer%(1<<18),outer>>18,h))
        for j in range(29-t):
            counts['live']+=len(current)
            counts['peak']=max(counts['peak'],sum(z.bit_length() for _,_,z in current))
            z=sum(z for _,_,z in current)
            assert 0<=z<1<<(768*(1+t+j))
            if j+t <= cap:
                counts['pairs'] += 1
                counts['limbs'] += j+t+1
                counts['retain'] += len(current)
                kept.update(z.to_bytes((t+j+1)*96,'little'))
            digest.update(z.to_bytes((t+j+1)*96,'little'))
            if j+t==28:
                break
            nxt=[]
            for a,c,h in current:
                if a or c:
                    counts['updates']+=1
                    counts['negative']+=int(h<0)
                    counts['high']+=int(c!=0)
                    counts['low']+=int(a!=0)
                    v=abs(h)*a+((abs(h)*c)<<768)
                    nxt.append((a,c,-v if h<0 else v))
            current=nxt
    assert digest.hexdigest()==expected[sh]
    print(sh, counts['pairs'], counts['limbs'], counts['live'],
          counts['retain'], kept.hexdigest(), flush=True)
