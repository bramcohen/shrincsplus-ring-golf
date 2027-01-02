"""Transform the W21.84 reproduction into a two-radix arithmetic check."""
import sys
from hashlib import sha256
from textwrap import indent
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='c4895e62a14fd65ba20f88a89afce24169d474fd92ef2d370c6086e471920708'
i=s.index('B = 142')
j=s.index('stats = Counter()')
s=s[:i]+'''def radix(bits):
    global B,R,STRIDE,CELL,ONES51,MASK51,TOP_SHIFT
    B=bits
    TOP_SHIFT=53*B
'''+indent(s[s.index('R = 1 << B'):j],'    ')+'''
radix(128)
def scatter():
    pos=[128*r for r in range(64)]
    for bit in reversed(range(6)):
        hi=sum(((1<<60)-1)<<pos[r] for r in range(64) if (r>>bit)&1)
        lo=sum(((1<<60)-1)<<pos[r] for r in range(64) if not (r>>bit)&1)
        yield lo,hi,14<<bit
        pos=[p+((14<<bit) if (r>>bit)&1 else 0) for r,p in enumerate(pos)]
        assert all(b-a>=128 for a,b in zip(pos,pos[1:]))
    assert pos==[142*r for r in range(64)]

def widen(bank):
    steps=list(scatter())
    def expand(z):
        old=z
        for lo,hi,dist in steps:
            z=(z&lo)+((z&hi)<<dist)
        assert z==sum(((old>>(128*r))&((1<<128)-1))<<(142*r) for r in range(64))
        stats['expanded']+=1
        return z
    return {s:[(v,expand(p)) for v,p in row] for s,row in bank.items()}

'''+s[j:]
s=s.replace('2**74','2**(B-68)').replace('1<<133','1<<(B-9)')
s=s.replace('    edges,grouped=edges','''    global wide
    edges,grouped=edges
    if mode=='reuse':
        assert B==142
        edges,grouped=wide''')
s=s.replace('        packed = {','''        if j==5:
            print('low radix',sorted(stats.items()),flush=True)
            bank=widen(bank)
            radix(142)
            wide,_=kernel()
            edges,grouped=wide
        packed = {''')
print(s,end='')
