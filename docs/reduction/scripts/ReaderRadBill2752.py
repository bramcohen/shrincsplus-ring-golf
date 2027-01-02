"""Test selector bounds from actual stored radii, including the excluded k=0."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='4c213032fdedc491d48bb91825335016afd903b64a84417d34a1eeb4320fb89b'
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)

sub('def audit():','''import re

# As in RadiusRebuild2752 at ca401d022.
def radii(tag):
    text=subprocess.check_output(['git','show',
        f'6263f64d0:src/Uniform2752FinalPProductCell{tag}Defs.lean'],text=True)
    data={}
    for line in text[text.index('def rawRad'):text.index('def radLeaf')].splitlines():
        if z:=re.fullmatch(r'  \\| (\\d+) =>',line):
            b=int(z[1])
        if z:=re.fullmatch(r'      \\| (\\d+) =>',line):
            k=int(z[1])
        if z:=re.fullmatch(r'          \\| (\\d+) => 0x([0-9a-f]+)',line):
            data[b,k,int(z[1])]=int(z[2],16)
    return data

def audit():''')
sub('            vals=evaluate(tree,q)','''            vals=evaluate(tree,q)
            rad=radii(tag)''')
sub('                    Z=F','''                    Z=F
                    if k<=8:
                        U=[rad.get((b,k,m),0) for m in range(N+1)]
                        assert U==[(x+Y-1)//Y for x in F]
                        if k:
                            counts['coveredRows']+=1
                            counts['coveredInputs']+=N+1
                            counts['saved']+=sum(k+m+1 for m in range(N+1 if sh else 1))''')
sub('                        Z=[d*x+p*y','''                        if k<=8:
                            cost=scale*sum(comb(w,i)*4**i*z for i,z in enumerate(U))
                            assert new<=cost*Y
                            if k:
                                counts['coveredBills']+=1
                                assert cost*Y<=limit
                            elif cost*Y>limit:
                                assert w==N
                                if not counts['misses']:
                                    print(tag,b,k,w,new<=limit,cost*Y>limit)
                                counts['misses']+=1
                            U=[d*x+p*y for x,y in zip(U,U[1:])]
                        Z=[d*x+p*y''')
print(s,end='')
