"""Enumerate subsets of the eight existing Duo rows under the H1 cap."""
import re
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeEarly import weights, LOADS, T

src = HERE.parents[2] / "src"
text = (src / "Uniform2754PairedHighCaps.lean").read_text().split("def route")[0]
price = {(int(k), int(q)): int(p) for k, q, p in
         re.findall(r"\| (\d+),(\d+) => (\d+)", text)}
rows = [(k, q) for k in range(3) for q in (30, 34, 44) if (k, q) != (2, 30)]
W = weights()
deep = F(520025277, T)
cap = F(71358, 100)

def cost(drop):
    kept = (set(rows) - set(drop)) | {(k, q) for k in range(3) for q in (50, 73)}
    return sum(W[16 << k, q] * price[k, min(r for j, r in kept if j == k and r >= q)]
               for k, q in sorted(LOADS)) / (T * 2**192)

base = cost(())
print('scaled baseline', float(base*4379/4002))
assert 108586244 <= base*4379/4002*10**6 <= 108586245
print("available deep ticks using compare", int((cap - F(108586245, 10**6)*4002/4379)*T))
for r in rows:
    print(r, float(cost([r])-base))
for n in range(len(rows), -1, -1):
    valid = [(cost(d)+deep,d) for d in combinations(rows,n) if cost(d)+deep <= cap]
    if valid:
        for h,d in sorted(valid):
            print(d, float(h), int((cap-h)*T))
        break
