"""Exhaustive small domains and direct comparison against six prior sources."""
from pathlib import Path
from itertools import product
import base64
import re
import runpy
import subprocess

root = Path(__file__).resolve().parents[3]
codec = runpy.run_path(str(root/'generators/short_copy_2752.py'))
ref = 'd94caa134b9a7f21655a08c8834d8e1a28516bed'
def prior(p):
    return subprocess.check_output(['git','show',ref+':'+p],text=True)
def legacy(text):
    src = base64.b85decode(text)
    i = 0
    out = bytearray()
    while i<len(src):
        t=src[i]
        i+=1
        if t<128:
            out.extend(src[i:i+t+1])
            i+=t+1
        else:
            d=256*src[i]+src[i+1]
            i+=2
            for _ in range(t-125):
                out.append(out[-d])
    assert i==len(src)
    return bytes(out)


def exhaustive(data):
    n=len(data)
    cost=[0]+[10**6]*n
    for i in range(n):
        for k in range(1,min(32,n-i)+1):
            cost[i+k]=min(cost[i+k],cost[i]+k+1)
        for j in range(i):
            for k in range(1,min(130,n-i)+1):
                if data[i+k-1]!=data[j+k-1]:
                    break
                if k>=3:
                    cost[i+k]=min(cost[i+k],cost[i]+3)
                if 2<=k<=25 and i-j<=1024:
                    cost[i+k]=min(cost[i+k],cost[i]+2)
    return cost[-1]


def check(data):
    text=codec['encode'](data)
    assert codec['decode'](text)==data
    return len(base64.b85decode(text))

count=0
for n in range(12):
    for digits in product(range(2),repeat=n):
        data=bytes(digits)
        assert check(data)==exhaustive(data)
        count+=1
filler = bytes(v for j in range(4) for k in range(124) for v in (32+j,36+k))
assert len(filler)==992
for data in [bytes(range(131)),bytes(132),bytes(range(40))*4,
             bytes(range(32))+filler+bytes(range(25)),
             bytes(range(32))+filler+b"x"+bytes(range(25))]:
    assert check(data)==exhaustive(data)
print('checked',count,'binary inputs and five boundary cases')
a=b=n=0
for name in ['ImageStreamFields2752','ImageStreamChunks2752','Uniform2752InteriorBandTransportCheck',
             'Uniform2752InteriorBandTransportCheckG','WarmPolicyData2752','Alias29HeaderTickets']:
    texts=re.findall(r'"([!-~]{3,}?)"',prior('src/'+name+'.lean'))
    for t in texts:
        data=legacy(t)
        new=codec['encode'](data)
        assert codec['decode'](new)==data
        a+=len(t)
        b+=len(new)
        n+=1
    print(name,len(texts),a,b)
print('streams',n,a,b,a-b)
