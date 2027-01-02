"""Replay the finite differences and emit the nine dated price rows."""
from hashlib import sha256
from pathlib import Path
import re,subprocess,sys
ref='54f42f48cb7c84c90a4b6ff4d5a7a566db517fe3'
s=subprocess.check_output(['git','show',ref+':src/Uniform2752RetainedDated.lean']).decode()
widths=(1,3,6,12)
def encode(a,b):
    z=shift=d=0
    for i in range(46):
        e=((a>>(16*i))%65536)-((b>>(16*i))%65536)
        v=e-d
        d=e
        if v==0:
            shift+=1
        else:
            r=2*(abs(v)-1)+(v<0)
            j=next(j for j,w in enumerate(widths) if r<2**w)
            z+=(1+2*j+8*r)<<shift
            shift+=3+widths[j]
    return z
def decode(z,b):
    a=d=0
    for i in range(46):
        if z%2:
            w=widths[(z>>1)%4]
            r=(z>>3)%2**w
            v=r//2+1
            d=(d+(v if r%2==0 else 65536-v))%65536
            z>>=3+w
        else:z>>=1
        a+=(((b>>(16*i))+d)%65536)<<(16*i)
    assert z==0
    return a
prev=[0]*72
out=''
last='(List.replicate 72 0)'
for k in (1,2,3,4,5,8,13,20,33):
    body=s.split('def datedRow'+str(k)+' ')[1].split('  0\n\n')[0]
    lines=re.findall(r'if j = (\d+) then \(if b then (0x[0-9a-f]+) else (0x[0-9a-f]+)\)',body)
    assert [int(l[0]) for l in lines]==list(range(36))
    a=[int(v,16) for _,x,y in lines for v in (y,x)]
    codes=list(map(encode,a,prev))
    assert list(map(decode,codes,prev))==a
    out+=f'''private def prices{k} : List Nat := eval% List.zipWith decodeDate [{','.join(map(hex,codes))}] {last}
def datedRow{k} (j : Nat) (b : Bool) : Nat := prices{k}.getD (2*j+b.toNat) 0

'''
    last=f'prices{k}'
    prev=a
print(len(out.encode()),sha256(out.encode()).hexdigest())
if len(sys.argv)==2:Path(sys.argv[1]).write_text(out)
