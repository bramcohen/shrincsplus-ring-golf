"""Rebuild the complete carrier policy at tiers 6 through 54.

Run python3 -B generators/Uniform2754CompletePolicy.py --check from the root
or omit --check to print the replacement table. See Uniform2754HighLoadCarrierPolicy.md
for the four finish rules. Only feasibility depends on the tier. Cache a state
until the first tier at which a child or its own feasibility could change.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys

DATES = (5, 6, 7, 8, 35, 36)
PENALTIES = (3, 8, 15)
TIERS = range(6, 55)
ONE = {(0, 0, 0): Fraction(1)}
BEGIN = "-- BEGIN TABLE"
END = "-- END TABLE"


def accumulate(dst, left, right, scale=1):
    for (i, r, a), u in left.items():
        for (j, s, b), v in right.items():
            dst[i+j, r+s, a+b] += u * v * scale


def sweep(date, penalty):
    limit = 8 if date <= 34 else 7
    widths = [(512 >> i) - (512 >> limit) for i in range(1, limit)]
    terms = []
    for i in range(1, limit):
        early = int((date-1) % 4 + 1 + i + 1 <= 4)
        power = i - 9 + (1 if date == 36 else 0 if date == 35 else -1)
        terms.append({(1, 0, early): 1 + 2**i, (1, 1, early): 3 * Fraction(2)**power})

    @cache
    def unit(i, r, a):
        return penalty**r * Fraction(11, 1000)**max(0, a-r) * Fraction(17, 1000)**min(i-r, i-a)

    def price(row):
        return sum(value * unit(*key) for key, value in row.items())

    @cache
    def finish(i, g, count):
        if g <= 0 or count == 0:
            return ONE
        out = Counter()
        for j in range(i, len(widths)):
            w = widths[j]
            accumulate(out, terms[j], finish(i, g-w, count-1), Fraction(min(w, g), g))
        return out

    @cache
    def best(i, g):
        return min(((price(row), code, row) for code in (0, 2, 3, 1)
                    for row in [finish(i, g, code)]), key=lambda x: x[0])

    states = {}

    def visit(q, i, g, horizon):
        if g <= 0:
            return ONE, TIERS.stop, None
        if i == len(widths):
            return {}, TIERS.stop, None
        w = widths[i]
        if q*w < g:
            return {}, (g+w-1)//w, None
        key = i, g, horizon
        if key in states and q < states[key][1]:
            return states[key]
        cost, code, row = best(i, g)
        expiry = TIERS.stop
        if horizon:
            prefix, total = ONE, Counter()
            for m in range(min(horizon, (g+w-1)//w) + 1):
                child, until, _ = visit(q, i if m == horizon else i+1, g-m*w, horizon-m)
                expiry = min(expiry, until)
                accumulate(total, prefix, child)
                nxt = Counter()
                accumulate(nxt, prefix, terms[i], Fraction(1, m+1))
                prefix = nxt
            if price(total) < cost:
                code, row = 4, total
        states[key] = row, expiry, code
        return states[key]

    for q in TIERS:
        rows = {}
        for i, width in enumerate(widths):
            for horizon in range(5):
                runs = []
                for g in range(1, min(q*width, 512)+1):
                    code = visit(q, i, g, horizon)[2]
                    if not runs or runs[-1] % 8 != code:
                        runs.append(8*g + code)
                rows[i, horizon] = runs
        yield q, rows


def generate():
    lines = []
    for c, date in enumerate(DATES):
        for p, penalty in enumerate(PENALTIES):
            tables = dict(sweep(date, penalty))
            for i, horizon in tables[6]:
                key = ((c*3+p)*8+i)*5+horizon
                lo = 6
                for hi in TIERS:
                    runs = tables[lo][i, horizon]
                    if hi == TIERS[-1] or tables[hi+1][i, horizon] != runs:
                        body = ','.join(map(str, runs))
                        lines.append(f'  ({key},{lo},{hi},[{body}])')
                        lo = hi+1
    return '\n'.join([BEGIN, 'def table : List (ℕ × ℕ × ℕ × List ℕ) := [',
                      ',\n'.join(lines), ']', END])


if __name__ == '__main__':
    result = generate()
    if '--check' in sys.argv:
        path = Path(__file__).resolve().parents[1] / 'src' / 'Uniform2754CompletePolicy.lean'
        src = path.read_text()
        sys.exit(src[src.index(BEGIN):src.index(END)+len(END)] != result)
    print(result)
