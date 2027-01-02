"""Use the low seven cells of each wider batch as the paired subbatch."""
from hashlib import sha256
import sys
s=sys.stdin.read()
kind=sys.argv[1]
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)

if kind=='run':
    assert sha256(s.encode()).hexdigest()=='ceb248fa2f18deb9a5fe22b0b2f70a8aea685d668666bfc9ba273839fa2ff624'
    sub('    batches = [(\'single\',[(q,16) for q in (9,10,11,26,27)])]', '    batches = []')
    sub('            batches.append((mode,[(q,u) for q in range(q0,q0+7)]))','''            qs=list(range(q0,q0+7))
            if u==16:
                qs+= [9,10,11] if q0==12 else [26,27]
            batches.append((mode,[(q,u) for q in qs]))''')
    sub('                assert acc.bit_length() <= 65462','''                assert acc.bit_length() <= B*(64*size+13)
                stats['maxWord']=max(stats['maxWord'],acc.bit_length())
                stats['edgeCells']+=size''')
    sub('                return stage4[address]','''                d,p=stage4[address]
                return d%(1<<(2*B*size)),p%(1<<(CELL*size))''')
elif kind=='cuts':

    assert sha256(s.encode()).hexdigest()=='37a3a5f39488293a2e1b3adbdb4b820c4e92568be4adffef4cce893220df22a4'
    sub('Path(__file__).resolve().parent',"Path.cwd()/'docs/reduction/scripts'")
    sub('    batches = [(\'single\',[(q,16) for q in (9,10,11,26,27)])]', '    batches = []')
    sub('            batches.append((mode,[(q,u) for q in range(first,first+7)]))','''            qs=list(range(first,first+7))
            if u==16:
                qs+= [9,10,11] if first==12 else [26,27]
            batches.append((mode,[(q,u) for q in qs]))''')
else:
    raise ValueError(kind)
print(s,end='')
