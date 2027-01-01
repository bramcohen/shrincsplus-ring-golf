"""Combine the four shifts at stage three in the 32-offer prefix replay."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='1b2ce4abf1397e0d714bda07e7ad83caf30b7a9fea21844d9f63b8063601705f'
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
sub('                b = (b << STRIDE)', '''                if j==3:
                    a=(a<<(2*B))+top
                    b=(b<<(54*B))+panel
                    continue
                b = (b << STRIDE)''')
sub('            return b\n','            return (a,b) if j==3 else b\n')
sub('                    for m,role,older,shift,wt in terms:', '''                    mergedShift={}
                    for m,role,older,shift,wt in terms:''')
sub('                        tag = key,shift,wt','''                        if j==3:
                            mergedShift.setdefault(key,[0]*4)[shift]+=wt
                            stats['raw3']+=1
                            continue
                        tag = key,shift,wt''')
sub('                    parts[0] += base','''                    if j==3:
                        top=poly=0
                        for key,weights in mergedShift.items():
                            tag=key,tuple(weights)
                            n=len(now)
                            if prefix and n<len(old) and old[n][0]==tag:
                                top,poly=old[n][1]
                                stats['shared3']+=1
                            else:
                                prefix=False
                                a,bp=bundle(*key)
                                top+=sum(weights)*a
                                mul=sum(wt<<(B*(3-s)) for s,wt in enumerate(weights))
                                poly+=mul*bp
                                stats['made3']+=1
                                stats['limbs3']+=(mul.bit_length()+63)//64
                                stats['split3']+=width
                            now.append((tag,(top,poly)))
                        panel=0
                        for t in range(width):
                            z=(extra>>(2*B*t))&(R**2-1)
                            val=pay+((top>>(2*B*t))&(R**2-1))
                            assert val+z+2**68<R
                            lanes=((poly>>(B*(54*t+3)))&C.PANEL)+pay*C.ONES
                            panel+=(lanes+(val<<TOP_SHIFT))<<(STRIDE*t)
                        assert poly < R**(54*width)
                        parts[0]=panel
                    else:
                        parts[0] += base''')
print(s,end='')
