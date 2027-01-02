"""Test a single growing reverse vector against W21.69."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='7f17c2b2e737b9a5a32c9773f7cd7661e3a51042f5d5120c2e1336b3edef0161'
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
sub('                reverse=[]','''                reverse=[]
                even=odd=prefix=0
                power=1
                counts['streams']+=1''')
sub('                    reverse.append','''                    t=vals[(b+1)*(q+1)+n]
                    assert t<1<<360
                    prefix=((12321*prefix)<<768)+power*t
                    even,odd=((12321*odd)<<1536)+power*t,12321*even
                    assert (even,odd)==(v&mask,(v>>768)&mask)
                    power*=10000
                    assert v==prefix
                    counts['maxPrefix']=max(counts['maxPrefix'],prefix.bit_length())
                    reverse.append''')
print(s,end='')
