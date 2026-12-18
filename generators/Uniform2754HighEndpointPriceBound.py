"""Exact-rational upper bound on the projected endpoint prices, against the booked charge.

The review's retained charge for a cell is

    usedTicks = 1 + ceil(used * 1025 * 1024)

which holds in all 5694 rows of Uniform2754ChainRepairPhysicalCarrierStopEnd.csv,
so a certificate for a cell is

    price <= (usedTicks - 1) / (1025 * 1024).

The coefficients are exact (Uniform2754HighEndpointMarkerExact.py) and so are
the EndDebit targets, which that script builds from the decimal strings in
alias29_high_totals.csv by exact rational arithmetic with no floating point at
all.  Only the moments are stored doubles, so each of those is rounded UP to the smallest
rational at or above the stored value.  That is sound provided the archive's
moments bound the true moments, which is a stated arithmetic obligation; the
rounding costs at most 1.4e-15 relative, against a worst-case headroom of 8.6e-8.
"""
import csv, importlib.util, json
from fractions import Fraction as F
from pathlib import Path

# high_extend_mom.cpp prints with setprecision(15), and the archive's longest
# mantissa is 15 digits, so a stored value stands for a computed value within
# half an ulp of its last printed digit: at most 5e-15 relative, worst case a
# leading digit of 1.  MARGIN is that, rounded up, and it is NOT a bound on the
# generator's own accumulated error -- see the module docstring.
MARGIN = F(1, 10**14)

def up(x, margin=MARGIN):
    """Smallest exact rational at or above what a stored value stands for."""
    f = F(x)
    return f if f <= 0 else f * (1 + margin)

def init_scale(u, t):
    L = 1 << t
    return max(F(1), F(2048*((u*L+2048)//2049 - L//2049), L*(u-1)) if u*L > 1024 else F(0))

def g(u, t):
    return max(init_scale(u, h) for h in range(t, 46))

def load():
    marker = json.load(open('Uniform2754HighEndpointMarkerExact.json'))
    mom = {}
    for f in [Path('high_extend_normmom.txt'), *sorted(Path('.').glob('pack_high_more*.txt'))]:
        for a in map(str.split, f.open()):
            mom[tuple(map(int, a[:3]))] = [F(s) for s in a[3:]]
    spec = importlib.util.spec_from_file_location('ed', 'Uniform2754ChainRepairPhysicalEndDebit.py')
    md = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(md)
    return marker, mom, md.targets

def price_up(marker, mom, u, q, t, sz):
    G = g(u, t)
    mv = mom[u, q, t]
    tot = F(0)
    for c in range(3):
        for k in range(q + 1):
            if min(11, c + k) != sz:
                continue
            mc = marker[c][k]
            if not mc:
                continue
            tot += (F(mc) * up(mv[k]) * G**k * F(2*q, 2**min(11, 46-t))
                    * (2 if c + k >= 11 else 1) / F(1024)**c)
    return tot

def main():
    marker, mom, targets = load()
    rows = list(csv.DictReader(open('Uniform2754ChainRepairPhysicalCarrierStopEnd.csv')))
    proj = [r for r in rows if r['ordered'] == '' or F(r['used']) == F(r['projected'])]
    fail = 0
    worst = (F(0), None)
    tot = F(0)
    ticks = 0
    for r in proj:
        u, q, t, sz = int(r['width']), int(r['q']), int(r['t']), int(r['m'])
        # targets are exact Fractions, built by EndDebit from the decimal
        # strings in alias29_high_totals.csv by exact rational arithmetic with
        # no floating point anywhere, so they take no margin.
        p = price_up(marker, mom, u, q, t, sz) * targets[int(t > 32), u, q]
        cap = F(int(r['usedTicks']) - 1, 1025 * 1024)
        tot += p
        ticks += int(r['usedTicks'])
        if p > cap:
            fail += 1
        ratio = p / cap
        if ratio > worst[0]:
            worst = (ratio, (u, q, t, sz))
    print(f'projected-branch cells: {len(proj)}   booked ticks: {ticks}')
    print(f'cells over the booked charge: {fail}')
    print(f'tightest cell price/cap: {float(worst[0]):.10f} at (u,q,t,m) = {worst[1]}')
    print(f'total priced: {float(tot)} microG')

if __name__ == '__main__':
    main()
