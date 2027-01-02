"""Replay exact radius and scalar numerators through two parity products."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='4c213032fdedc491d48bb91825335016afd903b64a84417d34a1eeb4320fb89b'
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
sub('    digest=sha256()', '''    R=1<<768
    mask=(R-1)*sum(R**(2*i) for i in range(15))
    bank={}
    for sh,table in tables.items():
        for (k,m),cs in table.items():
            assert len(cs)==k+m+1 and all(0<=c<R for c in cs)
            bank[sh,k,m]=sum(c<<(768*i) for i,c in enumerate(cs))
    digest=sha256()''')
sub('                for k in range(q+1):','''                reverse=[]
                for n in range(q+1):
                    ts=[vals[(b+1)*(q+1)+i]*12321**(n-i)*10000**i for i in range(n+1)]
                    counts['maxWeight']=max(counts['maxWeight'],max(ts).bit_length())
                    assert max(ts)<1<<752
                    v=sum(t<<(768*(n-i)) for i,t in enumerate(ts))
                    reverse.append((v&mask,(v>>768)&mask))
                    counts['vectors']+=1
                    counts['vectorTerms']+=n+1
                for k in range(q+1):''')
sub('                    Y=r*', '''                        if cs:
                            n=k+m
                            x=bank[sh,k,m]
                            a,b1=x&mask,(x>>768)&mask
                            v,w=reverse[n]
                            if n%2:
                                prod=a*w+b1*v
                            else:
                                prod=a*v+((b1*w)<<1536)
                            z=(prod>>(1536*(n//2)))%(R*R)
                            assert z*(32768*r*10000)**(q-n)==F[-1]
                            counts['maxProd']=max(counts['maxProd'],prod.bit_length())
                            counts['radius' if k<=8 else 'scalar']+=1
                            counts['terms']+=n+1
                            if not k:
                                counts['repeat']+=1
                                counts['repeatTerms']+=n+1
                    Y=r*''')
print(s,end='')
