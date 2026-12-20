"""Check the uncapped comparison over all served cuts.

Run python3 tools/incomplete_projection.py. With --phase FILE, also compare
the rounded factors with the phase column of a GapPhase export. No kernels
or per-term choices are needed. This is an arithmetic diagnostic only.
"""
import argparse
import csv
import re
import sys
from fractions import Fraction
from functools import cache
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'generators'))
from deep_shapes import total


@cache
def first_window_counts(q):
    # Enumerate candidate cardinalities n in OrbitFirstScreen.stepLimits.
    # Bisection proposes a bound. Verify it independently using the two
    # rejection tests of OrbitFirstScreen.checks at every cardinality.
    known = {45: 2*q}
    previous = 3*q
    for t in range(44, 0, -1):
        def possible(n, exits):
            fees = 0
            for h in range(1, min(11, 45-t)+1):
                width = min(n, 2**h, ((n+q)*2**h + 2048*exits)//2049)
                if h == 1:
                    first = width
                fees = 2*fees + width
                e = known[t+h]
                discount = min(width, q*first) * max(0, e-2) if h == 11 else 0
                if n*2**h > q*fees + e*width - discount:
                    return False
            return True

        best = q
        known[t] = 0
        for n in range(min(2049, total(q, t), previous), 0, -1):
            if n+q <= best:
                break
            upper = min(2049-n, n+q)
            if not possible(n, upper):
                continue
            known[t] = max(known[t], n)
            lower = -1
            while upper > lower+1:
                middle = (upper+lower)//2
                if possible(n, middle):
                    upper = middle
                else:
                    lower = middle
            best = max(best, n+q-upper)
        # In stepQuote the exits argument is an upper bound. There is
        # no need to assume the discounted quote is monotone in exits.
        for n in range(known[t]+1, min(2049, total(q,t), previous)+1):
            assert not possible(n, min(n+q, 2049-n))
        for n in range(best-q+1, known[t]+1):
            assert not possible(n, min(n+q-best-1, 2049-n))
        previous = best
    return known


@cache
def window(q, t, w):
    if t == 46:
        return min(q, w)
    bound = min(w, first_window_counts(q)[t])
    if w <= 1024:
        bound = min(bound, (q+window(q, t+1, 2*w))//2)
    return bound


def corrections():
    source = (ROOT / 'src/Uniform2754IncompletePhaseData.lean').read_text()
    factors = {}
    capped = 0
    seen = set()
    for q in range(4, 29):
        block = source.split(f'def PH{q} :')[1].split(']')[0]
        old = {}
        for fields in re.findall(r'\((\d+), (\d+), \((\d+), (\d+)\)\)', block):
            b, t, n, e = map(int, fields)
            old[b, t] = Fraction(n, 2**e)
        for t in range(2, 29):
            reach = {t: Fraction(1)}
            for r in range(t+1, 44):
                reach[r] = min(reach[r-h] * min(1, Fraction(q+window(q, r, 2**h), 2**h))
                               for h in range(1, min(11, r-t)+1))
            ratio = Fraction(1)
            for b in (28, 32, 36, 40, 44):
                if b < t+14 or (b == 40 and t > 23):
                    continue
                seen.add((q,t,b))
                projection = min(reach[r] * Fraction(2049, 2**min(11,b-r)) for r in range(t,b))
                assert projection <= Fraction(2049, 2048)
                assert (projection > 1) == (old[b,t] == 1)
                capped += projection > 1
                ratio = max(ratio, projection / old[b,t])
            factors[q,t] = Fraction(ceil(ratio * 2**32), 2**32)
    print('eligible cuts, projections above one:', len(seen), capped)
    assert len(seen) == 2500 and capped == 190
    return factors


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--phase', type=Path)
    args = parser.parse_args()
    factors = corrections()
    if args.phase:
        keys = set()
        with args.phase.open() as fp:
            for row in csv.DictReader(fp):
                q, t, u = (int(row[name]) for name in ('q', 't', 'width'))
                assert (q,t,u) not in keys
                keys.add((q,t,u))
                assert Fraction(row['phase']) == factors[q,t]
        assert keys == {(q,t,u) for q,t in factors for u in (16,32,64)}
        print('matching phase fields:', len(keys))
