"""Direct checks of the two scans, menu recurrences and saturated arithmetic."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, comb, factorial, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuRows as rows
import Uniform2754WorkerThreeRetainSat2752 as sat


def pick(group, marked, plain=0):
    """Enumerate the three counts in the original scans."""
    for r, t, u in product(range(marked + 1), range(group - marked + 1), range(plain + 1)):
        times = comb(marked, r)*comb(group - marked, t)*comb(plain, u)
        yield r + t + u, r, times*4**r*2**t


def direct(q, state):
    out = Counter()
    for (k, i, g, c, f, m, h), z in state.items():
        free = q - k - i - g - c
        for t, r, x in pick(g, m):
            for e in range(free + 1):
                for v, w, y in pick(c, h):
                    n = t + v + e
                    if n > 25:
                        continue
                    N = q - k - n - i
                    U = g - t
                    a = z*x*y*comb(free, e)
                    for short in (False, True):
                        V, H = (c - v, h - w) if short else (0, 0)
                        for t8, u, cost in pick(U, m - r):
                            for extra in range(N - U + 1):
                                b0 = t8 + extra
                                Y = min(N - b0, U - t8 + V)
                                J = min(Y, m - r - u + H)
                                start = a*cost*comb(N - U, extra)
                                # Run step eight before the assignment also for
                                # age one. Count hits on its remaining positions.
                                for t1, r1, w1 in pick(i, f):
                                    b = b0 + t1
                                    for hits, _, w2 in pick(i - t1, f - r1):
                                        l = i - t1 - hits
                                        for old, _, w3 in pick(Y, J, N - b0 - Y):
                                            d = b + hits + old
                                            key = k + n, n, short, d, l, b
                                            out[key] += start*w1*w2*w3
    return out


def scan_check(q):
    state = {}
    for k, i, g, c in product(range(q + 1), repeat=4):
        if k + i + g + c <= q:
            flags = [range(1 + int(n > 0)) for n in (i, g, c)]
            for f, m, h in product(*flags):
                state[k, i, g, c, f, m, h] = len(state) + 1
    actual = sat.mid_rows(q, state)
    expected = direct(q, state)
    for (k, n, short, d, l), word in actual.items():
        for b in range(d + 1):
            word, digit = divmod(word, sat.B)
            assert digit == expected.pop((k, n, short, d, l, b), 0)
        assert not word
    assert not expected
    return len(state), len(actual)


def ticket_check(q, big):
    count = 0
    for k, m, poly in sat.front_rows(q, big):
        d = (m & -m).bit_length() - 1
        assert rows.front(q, d, k, 0, m, big) == poly
        count += 1
    for v, h, poly in sat.rear_rows(q, big):
        assert rows.rear(q, v, h, 2, big) == poly
        count += 1
    for fn in (rows.cook, rows.first, rows.early, rows.front, rows.rear):
        fn.cache_clear()
    return count


def fee_check(q, k, cut=4):
    # Sparse positive tickets exercise both sides of degree 12, the largest
    # allowed overlap and the distinction between the two menu families.
    left = [{(n, i): ((1 + big + n + 3*i) << (42*n)) + 5
             for n in range(q - k + 1) for i in {0, n // 2, n}} for big in (0, 1)]
    right = [{(e, s, j): ((2 + 3*big + s + e + j) << (42*e + 11*s)) + 7
              for e in range(q + 1) for s in range(min(k, e) + 1)
              for j in {0, e}} for big in (0, 1)]
    inputs = [sat.front_terms(tab, cut) for tab in left]
    tails = [sat.rear_terms(tab, cut) for tab in right]
    actual = sat.compose_fees(sat.overlap(q, k, inputs, cut), tails, cut)
    count = 0
    for s, p in product(range(k + 1), range(q - k + 1)):
        exact = [Fraction(0)]*(cut + 1)
        for d in range(p + 1):
            e = p + s - d
            for r in range(p - d + 1):
                n = d + r
                big = n > 12 or e > 12
                mult = factorial(p)*perm(p - d, r)
                for i in {0, n // 2, n}:
                    if i < r:
                        continue
                    a = Fraction(left[big][n, i], 2**(42*n))
                    for j in {0, e}:
                        z = Fraction(right[big][e, s, j], 2**(42*e + 11*s))
                        y = i - r + j
                        x = a*z*mult*comb(i, r)*128**y / 2048**p
                        exact[min(y, cut)] += x
        digits = tuple(ceil(x*2**(64 + 5*s + 2*p)) for x in exact)
        assert sat.buckets(actual[s, p]) == digits
        count += len(digits)
    return count


def thermal_check(cut=4):
    # A full coefficient expansion against an arbitrary terminal vector.
    count = 0
    for length in range(29):
        for medium in range(length + 1):
            low = length - medium
            coeff = [1]
            for w in [1]*low + [4]*medium:
                coeff = [16*a + w*b for a, b in zip(coeff + [0], [0] + coeff)]
            y = [2, 3, 5, 7, 11, 13, 17]
            test = [19, 23, 29, 31, 37, 41][:cut + 1]
            ans = sum(x*z*test[min(i + j, cut)] for i, x in enumerate(coeff)
                      for j, z in enumerate(y))
            pol = sat.full(y, cut)
            assert sat.dot(sat.mul(sat.factors(low, medium, cut), pol), test) == ans
            count += 1
    return count


def terminal_check(q, cut=4):
    # Use a non-monotone price divided by 128^i, and the actual c=6 pulse.
    den = sat.moments.DEN
    prices = [[den // 11 * (1 + (c + 5*i) % 13) * 128**i for i in range(q + 1)] for c in range(6)]
    prices.append([den] + [0]*q)
    last = {(h, 0, c): [int(v == c) for v in range(16)]
            for h in range(q + 1) for c in range(min(6, h) + 1)}
    hot = sat.hot_rows(q, last, prices, cut)
    count = 0
    for (h, _, c) in last:
        for i in range(q - h + 1):
            t = min(i, cut)
            terms = []
            for j in range(h - c + 1):
                scale = comb(h - c, j)*8**j*16**(h - j)
                k = min(cut, i + j)
                group = range(cut, q - c + 1) if k == cut else [k]
                price = max(Fraction(prices[c][a], den*128**a) for a in group)
                terms.append(scale*ceil(price*2**74))
            assert hot[h, 0][c][t] == sum(terms)
            count += 1
    return count


def price_grid(cut=4):
    """Emit record values and compare the price columns to the full input triangle."""
    table = sat.terminal_inputs()
    grid = []
    for c in range(6):
        row = []
        for i in range(29 - c):
            x = ceil(Fraction(2**74 * table[c][i], sat.moments.DEN * 128**i))
            if i > cut:
                x = max(x, row[-1])
            if i <= cut or x != row[-1]:
                print(c, i, x)
            row.append(x)
        grid.append(row)
    for q in range(3, 29):
        cols = sat.prices(q, table, cut)
        for c in range(min(q, 5) + 1):
            for t in range(cut + 1):
                x = grid[c][q - c if t == cut else t] if t <= q - c else 0
                assert cols[c][t] == x


def row27_contraction(source, table, columns, panels):
    """Expand all six coordinates directly, including the last one."""
    q = 27
    price = {}
    for c in range(7):
        row = [0]*6
        for i in range(q - c + 1):
            t = min(i, 5)
            quote = Fraction(table[c][i] << 74, sat.moments.DEN << (7*i))
            row[t] = max(row[t], ceil(quote))
        price[c] = row

    @cache
    def slots(low, medium):
        row = [0]*6
        for i, j in product(range(low + 1), range(medium + 1)):
            scale = 16**(low + medium - i - j)*4**j
            row[min(i + j, 5)] += comb(low, i)*comb(medium, j)*scale
        return row

    @cache
    def hot(h, b, v):
        row = [0]*6
        for c in range(min(h, 6) + 1):
            lane = source[4].get((h, b, c), ())
            if not lane:
                continue
            mult = lane[v] if v < 16 else sum(lane)
            for i in range(h - c + 1):
                scale = mult*comb(h - c, i)*8**i*16**(h - i)
                for t in range(6):
                    row[t] += scale*price[c][min(t + i, 5)]
        return row

    total = 0
    for k, charges in panels:
        masks = range(16 if k < 5 else 1)
        for j in range(k + 1):
            a = k - j
            lanes = defaultdict(Counter)
            for n in range(min(k, 25) + 1):
                for m, z in enumerate(source[3][k, n, j]):
                    if z:
                        key = n, bool(m & 3)
                        value = z << (8*(25 - n))
                        lanes[0][key] += value
                        if k < 5:
                            lanes[m][key] += value

            @cache
            def menu(m, key, p):
                row = [0]*6
                for s in range(a + 1):
                    data = charges[m, key].get((s, p))
                    if not data:
                        continue
                    coeff = [*data[:5], data[-1] - sum(data[:5])]
                    assert min(coeff) >= 0
                    scale = perm(a, s) << (a - s)
                    for i, x in enumerate(coeff):
                        for t, y in enumerate(slots(0, a - s)):
                            row[min(i + t, 5)] += scale*x*y
                return row

            for d in range(q - k + 1):
                length = q - k - d
                for b in range(min(25, d) + 1):
                    h = j + b
                    p = d - b
                    coarse = k >= 5 or h >= 6
                    value = 0
                    for m in ([0] if coarse else masks[1:]):
                        left = [0]*6
                        for l in range(length + 1):
                            v = 0
                            for (n, short), z in lanes[m].items():
                                word = columns.get((k, n, short, d, l), 0)
                                v += z*((word >> (512*b)) % 2**512)
                            scale = -(-v // 2**232)
                            for t, x in enumerate(slots(length - l, l)):
                                left[t] += scale*x
                        if not any(left):
                            continue
                        for v in ([16] if coarse else range(16)):
                            right = hot(h, b, v)
                            if not any(right):
                                continue
                            key = -1 if coarse else sat.rear_id(v, h)
                            fee = menu(m, key, p)
                            for i, x in enumerate(left):
                                if x:
                                    value += x*sum(y*right[min(5, i + t)]
                                                   for t, y in enumerate(fee))
                    exponent = 202 + 8*b + a + 4*q - 2*p
                    total += value << (544 - exponent)
            menu.cache_clear()
    return total


def row27_check():
    """Share the two scans and menu coefficients, then check the full contraction."""
    source = sat.books()
    table = sat.terminal_inputs()
    columns = sat.mid_rows(27, sat.early(27, source))
    z = row27_contraction(source, table, columns, sat.fee_inputs(27, 5))
    cap = ceil(Fraction(10**6*z, 2**544))
    assert cap == 53121805
    print(27, cap, hex(z))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--row27", action="store_true", help="replay the changed contraction")
    mode.add_argument("--prices", action="store_true", help="emit the terminal grid only")
    parser.add_argument("--six", action="store_true", help="check the extra coordinate")
    args = parser.parse_args()
    if args.row27:
        row27_check()
        return
    cut = 5 if args.six else 4
    if args.prices:
        price_grid(cut)
        return
    for q in (3, 5, 7):
        print("scan", q, *scan_check(q), flush=True)
    print("hot shifts", terminal_check(28, cut), flush=True)
    print("thermal products", thermal_check(cut), flush=True)
    cases = [(3, 1), (13, 0), (13, 7), (28, 5), (28, 14)]
    if args.six:
        cases += [(27, 4), (27, 5), (27, 13)]
    print("fee coordinates", sum(fee_check(q, k, cut) for q, k in cases), flush=True)
    for q, big in ((7, False), (13, False), (13, True)):
        print("ticket maps", q, big, ticket_check(q, big), flush=True)


if __name__ == "__main__":
    main()
