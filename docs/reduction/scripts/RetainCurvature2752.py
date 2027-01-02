"""Replay candidate envelopes for the published ceilings, not physical rows."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re

raw = (Path(__file__).resolve().parents[3] / 'src/Uniform2752RetainAssembly.lean').read_text()
p = [0] + list(map(int, re.findall(r'\d+',raw.split('def pairTicks')[1].split(':=')[1].split(']')[0])))
assert len(p) == 29 and sum(p) == 1016573717


def candidates(lo, hi, degree):
    for points in combinations(range(lo, hi+1), min(degree+1, hi-lo+1)):
        i, j, k = (points + (0,0))[:3]
        a = Fraction(p[j]-p[i],j-i) if j else 0
        b = (Fraction(p[k]-p[j],k-j)-a)/(k-i) if k else 0
        den = (j-i)*(k-j)*(k-i) if k else j-i if j else 1
        c0, c1, c2 = (int(den*c) for c in (p[i],a,b))
        values = [c0+(x-i)*(c1+(x-j)*c2) for x in range(lo,hi+1)]
        if all(y >= den*p[x] for x,y in enumerate(values,lo)):
            yield Fraction(sum(values),den), (lo, hi, points, a, b)


def fit(degree, blocks):
    dp = {(2,0):(0,())}
    for h in range(1,blocks+1):
        for hi in ([28] if h == blocks else range(h+2,29)):
            opts = []
            for j in range(h+1,hi):
                if (j,h-1) in dp:
                    cost, path = dp[j,h-1]
                    price, poly = min(candidates(j+1,hi,degree))
                    opts.append((cost+price,path+(poly,)))
            dp[hi,h] = min(opts)
    cost, path = dp[28,blocks]
    return (cost + 117578906)/10**6, path


for d,h in [(1,3),(2,2)]:
    cap, path = fit(d,h)
    print(cap,float(cap),path)
    assert cap == Fraction(1209143954 if d == 1 else 1221300677, 10**6)


def replay(rows, blocks):
    total = 117578906
    for l, r, i, j, w, z, bound in blocks:
        assert w+z == r-l+1 and 2*(w*i+z*j) == (l+r)*(r-l+1)
        c = [(r-t)*(r-t-1)//2-w*max(i-t-1,0)-z*max(j-t-1,0)
             for t in range(l,r-1)]
        second = [rows[t]+rows[t+2]-2*rows[t+1] for t in range(l,r-1)]
        assert min(c) >= 0 and max(second) <= bound*10**6
        anchor = w*rows[i] + z*rows[j]
        assert anchor + sum(a*b for a,b in zip(c,second)) == sum(rows[l:r+1])
        total += anchor + sum(c)*bound*10**6
        print((l,r), c, sum(c), max(second))
    return Fraction(total, 10**6)


three = [(3,16,5,12,5,9,4), (17,24,19,23,5,3,5), (25,28,26,28,3,1,18)]
four = [(3,10,4,8,3,5,1), (11,18,13,17,5,3,4),
        (19,24,20,23,3,3,5), (25,28,26,28,3,1,18)]
for schedule in (three, four):
    cap = replay(p, schedule)
    print(cap,float(cap),float(2576-cap))
    assert cap + 1326 <= 2576
