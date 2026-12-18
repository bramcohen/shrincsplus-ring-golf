"""D1 endpoint prices as exact rationals, in the form the Lean end bills need.

Run from trade2755:  python3 -B Uniform2754HighEndpointPrices.py [OUT.csv]

The review retains, for each cell, `usedTicks = 1 + ceil(used * 1025 * 1024)` ticks against a
weighted price `used`.  Taking the price of a cell to be

    price(k, e, j, m) = usedTicks(k, e, j, m) / (2^20 * weight(k, e))

rather than `used / weight(k, e)` is a relaxation, because 1025*1024 > 2^20 gives
usedTicks >= used * 2^20, and it makes every end bill a pure tick sum: the weight cancels, so

    weight(k, e) * sum_j sum_m price(k, e, j, m) = (sum_j sum_m usedTicks(k, e, j, m)) / 2^20,

and the endpoint total is the integer tick total over 2^20.  That is what `endpointTotal` needs,
and it holds for any weight, so it does not depend on reproducing the review's weights in Lean.

This script needs no live-only data: it reads the retained tick column and the endpoint weights
that the review itself publishes.
"""
import csv, sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from Uniform2754ChainRepairPhysicalEndDebit import targets

W = {16: 0, 32: 1, 64: 2}
TICK = F(1, 2 ** 20)


def fineEnd(q):
    return q if q <= 37 or q >= 54 else next(e for e in (40, 44, 49, 53) if q <= e)


rows = list(csv.DictReader(open('Uniform2754ChainRepairPhysicalCarrierStopEnd.csv')))

out = []
ticks = Counter()          # (k, group, j) -> ticks, group = fine endpoint or Lean endpoint
cellTicks = Counter()
relax = []
for r in rows:
    u, q, t, m = int(r['width']), int(r['q']), int(r['t']), int(r['m'])
    part = int(t > 32)                      # 0: fine grouping (t 27..32), 1: Lean grouping
    k, j, mi = W[u], t - 1, min(m, 11) - 3
    w = F(targets[part, u, q])
    assert w > 0, (u, q, t)
    tk = int(r['usedTicks'])
    used = F(r['used'])
    price = F(tk) * TICK / w                # the relaxed price
    need = used / w                         # the price the review actually needs
    assert price >= need, (u, q, t, m)
    relax.append(F(tk) - used * 2 ** 20)      # absolute slack of the relaxation, in ticks
    out.append(dict(k=k, load=q, j=j, m=mi, size=m,
                    grouping='fine' if part == 0 else 'lean',
                    group=fineEnd(q) - 1 if part == 0 else None,
                    usedTicks=tk, weight=str(w), price=str(price)))
    ticks[k, q, j] += tk
    cellTicks[k, q, j, mi] += tk

total = sum(t for t in cellTicks.values())
print(f'cells {len(out)}  ticks {total} = {total * TICK} = {float(total * TICK):.6f} micro-G')
print(f'  (selector CarrierStopEnd total 9.011692)')

# the relaxation is the rounding the review already pays: at most one tick plus the gap between
# 1025*1024 and 2^20 per cell, so report it in ticks rather than as a ratio
print(f'relaxation slack: worst cell {float(max(relax)):.3f} ticks, '
      f'total {float(sum(relax)):.1f} ticks = {float(sum(relax) * TICK):.6f} micro-G, '
      f'against {total} ticks retained')

# per-date totals, which is how the end bills are summed
byDate = Counter()
for (k, q, j, mi), tk in cellTicks.items():
    byDate[j] += tk
print('ticks by Lean date j:')
for j in sorted(byDate):
    print(f'  j={j} (t={j+1})  {byDate[j]:>9d}  {float(byDate[j] * TICK):.6f} micro-G')

# split into the two end bills of programFine: j in [26,32) is the fine bill, j in [32,44) coarse
fine = sum(tk for (k, q, j, mi), tk in cellTicks.items() if 26 <= j < 32)
coarse = sum(tk for (k, q, j, mi), tk in cellTicks.items() if 32 <= j < 44)
print(f'fine end bill   j in [26,32): {fine} ticks = {float(fine * TICK):.6f} micro-G')
print(f'coarse end bill j in [32,44): {coarse} ticks = {float(coarse * TICK):.6f} micro-G')
assert fine + coarse == total
print(f'endpointTotal E = {total}/2^20 = {F(total) * TICK}')

if len(sys.argv) > 1:
    with open(sys.argv[1], 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(out[0]), lineterminator='\n')
        w.writeheader()
        w.writerows(out)
    print('wrote', sys.argv[1])
