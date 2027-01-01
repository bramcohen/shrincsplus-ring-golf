"""Replay the clipped product using only historical aggregate inputs and compare all bins."""
from ast import literal_eval
import subprocess
import re
tables=[]
for i in range(34):
    text=subprocess.check_output(['git','show',f'3ebc95883:src/Uniform2752InteriorBandSieveBinsData{i}.lean']).decode()
    tables.append(literal_eval(text.split('def rows : Rows :=')[1].split('theorem')[0].strip()))
keys=[(i,m,e,r) for i,rows in enumerate(tables) for m,e,r in rows]
a={}
for z in range(7):
    t=subprocess.check_output(['git','show',f'3ebc95883:src/Uniform2752InteriorBandSieveAggData{z}.lean']).decode()
    for e,h,s in re.findall(r'^def d(\d)(\d) .* := (.*)$',t,re.M):
        for k,v in literal_eval(s):
            a[int(h),int(e)*7+z,k//129,k%129]=v

B=1<<288
L=B**129
E=[1]+[0]*128
R={}
V={}
for i in range(34):
    assert sum(E)==109**i<2**224
    R[i]=sum(v<<(288*(128-d)) for d,v in enumerate(E))
    V[i]=E
    F=[0]*129
    for d,v in enumerate(E):
        for s,k in [(4,63),(8,31),(16,15)]:
            F[min(128,d+s)]+=k*v
    E=F
ref={}
for i,m,e,rows in keys:
    for l,pairs in rows:
        for c,v in pairs:
            assert v and (i,m,e,c,l) not in ref
            ref[i,m,e,c,l]=v
assert all(0<v<2**50 for v in a.values())
S={}
for (e,c,m,g),v in a.items():
    S[e,c,m]=S.get((e,c,m),0)+(v<<(288*g))
words=live=fields=terms=0
for i in range(34):
    for m in range(34):
        for e in range(3):
            G=[g for g in range(129) if (m,g)!=(3,0) and any((e,c,m,g) in a for c in range(21))]
            for c in range(21):
                words+=1
                x=0
                if G and i<=m:
                    x=S.get((e,c,m-i),0)//B**i*B**i
                if x:
                    live+=1
                    terms+=129-i
                    p=x*R[i]
                    z=((p//L)*B+(p%L)%(B-1))%B**(1+max(G))
                    while z:
                        g=(z.bit_length()-1)//288
                        v=z>>(288*g)
                        assert ref.pop((i,m,e,c,g))==v
                        z-=v<<(288*g)
                        fields+=1
assert not ref
print(words,live,fields,terms)

# Compare the unmasked rowSum separately at both aggregate widths.
def encB(w,d,t):
    if d==0 or len(t)<2:
        return sum(v<<(w*k) for k,v in t)
    return encB(w,d-1,t[:len(t)//2])+encB(w,d-1,t[len(t)//2:])
from hashlib import sha256
D=sha256()
words=live=0
for e in range(3):
    for c in range(21):
        t=[(129*m+g,v) for (h,d,m,g),v in a.items() if h==e and d==c]
        assert t==sorted(t,reverse=True)
        wide,narrow=[encB(w,12,t) for w in (288,72)]
        for m in range(34):
            y=(narrow>>(72*129*m))&((1<<(72*129))-1)
            gaps=[(g,(y>>(72*g))%2**72) for g in range(129) if (y>>(72*g))%2**72]
            for i in range(34-m):
                x=((wide>>(288*(129*m+i)))&((1<<(288*(129-i)))-1))<<(288*i)
                p=x*R[i]
                actual=(p>>(288*129))*B+(p&(L-1))%(B-1)
                E=V[i]
                expected=sum(v*(sum(E[g:])+sum(E[g-l]<<(288*l) for l in range(1,g+1))) for g,v in gaps if g>=i)
                assert expected==actual,(i,m,e,c)
                D.update(actual.to_bytes(288*129//8,'little'))
                words+=1
                live+=bool(actual)
print(words,live,D.hexdigest())
