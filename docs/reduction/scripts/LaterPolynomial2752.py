"""Compare the direct empty-prescription formula with all original later prices."""
from pathlib import Path
import sys
from math import prod

sys.path.insert(0, str(Path(__file__).resolve().parent))
from FrontPrices2752 import rows
import Uniform2754WorkerThreeEarlyPrices as prices
import Uniform2754WorkerThreeEarlyWave as wave

coverage = wave.coverage(29)
assert coverage == (206,)*17 + (207,)*6 + (208,)*4 + (209,211,214,217,220,224,227,227,225)
n = mismatch = 0
for e,j,b,_,word,(_,fields,_,_) in rows(Path(sys.argv[1])):
    def p(t):
        return (word >> (16*t)) % 65536
    for t in range(j+1,36):
        code, row, _ = prices.expansion(29, coverage[t])
        y = [max(32,p(t+9-i),p(t+10-i) if i else 0) for i in range(8)]
        h = sum(f * prod(y[i] for i in code[k]) for k,f in row)
        def amount(x,z):
            return (h + (x+z)*2**128 + 2**56-1)//2**56
        target = (fields >> (89*t)) % 2**89
        assert amount(max(32,p(t)),max(32,p(t+1))) == target
        mismatch += amount(p(t),p(t+1)) != target
        n += 1
assert (n,mismatch)==(10134,144)
print(n,mismatch)
