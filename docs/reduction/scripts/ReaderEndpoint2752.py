"""Instrument the W21.68 replay to test the two monotonicity witnesses."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='1a1ea4322ef30ad858ebb49ae9264f879bfbe1b59ec1a5f3284d404299e41941'
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)

sub('                    Z=F','''                    Z=F
                    H=[rad.get((b,k,m),0) for m in range(N+1)] if 1<=k<=8 else F
                    change=[100*d*(x+4*y)-111*(d*x+p*y) for x,y in zip(H,H[1:])]
                    bills=[]''')
sub('                        Z=[d*x+p*y','''                        bills.append(cost if 1<=k<=8 else new)
                        Z=[d*x+p*y''')
sub('    print(counts','''                    bills.reverse()
                    if all(x>=0 for x in change):
                        assert bills==sorted(bills)
                        counts['up']+=1
                        val=(100*d)**N*sum(comb(N,i)*4**i*h for i,h in enumerate(H))
                        assert val==bills[N]
                    elif all(x<=0 for x in change):
                        assert bills==sorted(bills,reverse=True)
                        counts['down']+=1
                        val=111**N*sum(comb(N,i)*p**i*d**(N-i)*h for i,h in enumerate(H))
                        assert val==bills[0]
                    else:
                        counts['fallback']+=1
                        if max(bills)>max(bills[0],bills[-1]):
                            wmax=bills.index(max(bills))
                            if not counts['interior']:
                                print(tag,b,k,N,wmax)
                            counts['interior']+=1
                        continue
                    counts['pairsChecked']+=N
                    counts['removed']+=N*(N+1)
    print(counts''')
print(s,end='')
