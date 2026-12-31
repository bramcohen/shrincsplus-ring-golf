"""Check grouped post-rounding front sums against all historical main tables."""
from ast import literal_eval
from hashlib import sha256
from base64 import b85encode,b85decode
import re,subprocess
rates=(30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66)
def pack(values):
    return sum(x<<(325*t) for t,x in enumerate(values))

def encode(vs):
    raw=bytearray()
    for v in vs:
        n=(v.bit_length()+7)//8
        assert n<=28
        raw.append(n)
        raw.extend(v.to_bytes(n,'little'))
    return b85encode(raw+bytes(-len(raw)%4))

def decode(payload):
    raw=b85decode(payload)
    pos=0
    vs=[]
    for t in range(168):
        n=raw[pos]
        pos+=1
        assert n<=28 and pos+n<=len(raw)
        vs.append(int.from_bytes(raw[pos:pos+n],'little'))
        pos+=n
    assert len(raw)-pos<=3 and not any(raw[pos:])
    return vs

tables=[]
for r in rates:
    text=subprocess.check_output(['git','show',f'3ebc95883:src/Uniform2752RetainedFrontMainR{r}.lean'],text=True)
    definition=text.split('def lit :')[1].split('\n\n')[0]
    rows=[]
    for i,body in re.findall(r'^  \| (\d+) => (\[.*\])$',definition,re.M):
        assert len(rows)==int(i)
        row=[0]*168
        for t,x in literal_eval(body):
            assert 0<=t<168 and row[t]==0 and 0<x<1<<320
            row[t]=x
        rows.append(row)
    assert len(rows)==30
    tab=literal_eval(text.split('def mainTab :')[1].split('\n\n')[0].split(' := ')[1])
    assert tab==list(map(sum,zip(*rows)))
    tables.append((rows,tab))

for width in [2,3,5,6,10,15,30]:
    digest=sha256()
    total=largest=values=0
    for rows,tab in tables:
        got=0
        for i in range(0,30,width):
            part=rows[i:i+width]
            vs=list(map(sum,zip(*part)))
            payload=encode(vs)
            assert decode(payload)==vs
            assert pack(vs)==sum(map(pack,part))
            got+=pack(vs)
            total+=len(payload)
            largest=max(largest,len(payload))
            values+=sum(bool(v) for v in vs)
            digest.update(payload+b'\n')
        assert got==pack(tab) and got.bit_length()<=325*168
        assert [got>>(325*t)&((1<<325)-1) for t in range(168)]==tab
    print(width,values,total,largest,607420-total,digest.hexdigest())
    if width==3:
        print(width,total,largest,607420-total,digest.hexdigest())
