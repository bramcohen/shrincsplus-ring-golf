"""Check exact transport reuse against the scalar band evaluation at 2,752."""

from ast import literal_eval
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeInteriorFold as F

W = 48
B = 1 << W
ZERO = (0,) * 10


def table(name):
    suffix = "G" if name == "JG" else ""
    path = SRC / f"Uniform2752InteriorBandTransportCheck{suffix}.lean"
    line = next(x for x in path.read_text().splitlines() if x.startswith(f"def {name} "))
    return literal_eval(line.split(":= ")[1])


N, G, L = map(table, ("JN", "JG", "LN"))
LONG = [rows[i] if i < len(rows) else [0]*8 for i in range(8) for rows in L]
assert [len(t) for t in [N, G, *L]] == [48, 130, 7, 6, 5, 4, 3, 2]
assert [max(map(sum, t)) for t in [N, G, LONG]] == [4040, 4040, 360]
assert 4040*(1 << 32) < B//2


def pack(values):
    return sum(x << (W*i) for i, x in enumerate(values))


def columns(rows):
    return tuple(map(pack, zip(*rows, strict=True)))


CN, CG, CL = map(columns, (N, G, LONG))


def product(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def reduce(word, count, stride=1):
    while count > 1:
        count = (count+1)//2
        high, low = divmod(word, B**(count*stride))
        guard = (B**(count*stride)-1)//(B-1)*(B//2)
        t = (guard + low - high) & guard
        word = high ^ ((low ^ high) & (t - (t >> (W-1))))
    return word


def enabled(b, f, group):
    lag = b-group
    return not 1 <= lag <= 3 or (f >> (lag-1)) & 1


def compile_band(sel):
    assert len(sel) == 36
    assert all(len(x) == 10 and 0 <= min(x) <= max(x) < 2**32 for x in sel)

    def get(t):
        return sel[t] if 0 <= t < 36 else ZERO

    long = [reduce(product(x[2:], CL), 8, 6) for x in sel]

    @cache
    def short(s):
        a = max(0, s-13)//4
        words = [0, 0]
        for i in range(4):
            t = s-10-i
            if 0 <= t < 36:
                words[t//4-a] += product(get(t)[2:], CN[8*i:8*i+8])
        x, y = words
        return (0, reduce(x, 48), reduce(y, 48), reduce(x+y, 48))

    def site(s, b, f, guard):
        def take(n):
            return get(s-n) if enabled(b, f, (s-n)//4) else ZERO

        value = take(10)[0] + 3*take(10)[1] + take(11)[1]
        if guard:
            value += 3*take(9)[0] + 7*take(9)[1]
            value += reduce(product((x for n in range(9, 14) for x in take(n)[2:]), CG), 130)
        elif s >= 10:
            a = (max(0, s-13))//4
            value += short(s)[enabled(b, f, a) + 2*enabled(b, f, a+1)]
        for k in range(6):
            t = s-14-k
            if 0 <= t < 36 and enabled(b, f, t//4):
                value += (long[t] >> (W*k)) % B
        return value

    return site


def requests(j, triple):
    for t in range(44):
        if t != j:
            for f in range(8):
                for s in range(t, t+2 if t < j else min(46, t+10)):
                    yield s, t//4, f, False, False
    for f in (1, 3, 5, 7):
        for s in range(44):
            yield s, s//4, f, False, False
    for f in (3, 7):
        yield 44, 11, f, True, False
    for f in range(8):
        for s in range(j+1, j+(3 if triple else 10)):
            yield s, j//4, f, False, True


def band_tables(sel):
    """Return the 36 triples and 36 rows of six for bandTables with FN."""
    assert len(sel) == 36
    assert all(len(row) == 10 and min(row) >= 0 for row in sel)

    def maximum(rows, prices):
        return max(product(row, prices) for row in rows)

    def short(s, mask):
        a = (s-10)//4
        prices = []
        for t in range(s-10, s-14, -1):
            row = sel[t] if t >= 0 and (mask >> (a-t//4)) & 1 else ZERO
            prices.extend(row[2:])
        return maximum(N, prices)

    triples = [tuple(short(s, m) for m in (1, 2, 3)) for s in range(10, 46)]
    later = [[maximum(rows, x[2:]) for rows in L] for x in sel]
    return triples, later


def lean_tables(sel):
    """A Lean expression of type Uniform2752InteriorBandRates.Tables."""
    return str(band_tables(sel))


def check(u, q, e, j, triple):
    calls = []
    original = F.X.transport

    def capture(guard, rows):
        value = original(guard, rows)
        calls.append((guard, rows, value))
        return value

    F.X.transport = capture
    try:
        F.P.rates(u, q, e, j, triple, cover_price=F.price)
    finally:
        F.X.transport = original
    keys = [k for k in dict.fromkeys(requests(j, triple)) if F.X.basic(u, q)[k[0]]]
    sel = [None]*36
    for (s, b, f, g, _), (guard, rows, _) in zip(keys, calls, strict=True):
        assert g == guard
        for n, x in enumerate(rows, 9):
            t = s-n
            if (g or n > 9) and 0 <= t < 36 and enabled(b, f, t//4):
                assert sel[t] in (None, x)
                sel[t] = x
            else:
                assert x == ZERO
    site = compile_band(sel)
    triples, later = band_tables(sel)
    for (s, b, f, g, _), (_, rows, value) in zip(keys, calls, strict=True):
        assert site(s, b, f, g) == value
        if not g and 10 <= s < 46:
            a = (s-10)//4
            m = enabled(b, f, a) + 2*enabled(b, f, max(0, a-1))
            short = (0, *triples[s-10])[m]
            late = sum(later[t][k] for k in range(6) if 0 <= (t := s-14-k) < 36
                       and enabled(b, f, t//4))
            early = rows[1][0] + 3*rows[1][1] + rows[2][1]
            assert early + short + late == value
    print((u, q, e, j, triple), len(calls), "scalar comparisons passed")


if __name__ == "__main__":
    for args in [(16, 22, 3, 7, False), (32, 15, 1, 11, True), (64, 4, 4, 2, False)]:
        check(*args)
