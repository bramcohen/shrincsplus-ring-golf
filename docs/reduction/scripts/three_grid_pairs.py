"""Coarse upward pilot including two-child service and late-visit restriction."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, partial
from itertools import product
from math import ceil, comb, factorial, lcm, perm, prod
from pathlib import Path
import importlib.util
import subprocess
import sys
import tempfile

spec = importlib.util.spec_from_file_location('row', Path(__file__).with_name('three_grid_row.py'))
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
P, H, S, m = (R.P, R.H, R.S, R.m)


def tables():
    # Same suffix, four admission tests at block 28.
    X, L = (R.X, R.U.L)
    half = partial(X.supply, slotter=partial(L.chosen, u=Q(1, 2)))
    _, suffix = next(X.tables(15, 32, half))
    rows = half(15, 28)
    result = []
    for count in range(4):

        def build(n, b):
            return {i: {key: v for key, v in counts.items() if key[2] - key[3] >= count} for i, counts in rows.items()}
        result.append(X.roll(15, 28, suffix, build))
    return result


def roles(s, single=False, near=False):
    g = P.shapes.near(s)
    out = Counter({0: Q(1 << g)})
    far, middle = (4, 2) if single else (6, 6)
    for x in (Q(far if s else 2, 1024), Q(middle, 1024), Q((1 if near else 2) << g, 512)):
        for n, v in list(out.items()):
            out[n + 1] += x * v
    return out
G = sum((roles(s) for s in range(3)), Counter())


@cache
def color(k, g, h, n):
    f = factorial(g + h + n)
    total = 0
    for a in range(n + 1):
        for l in range(g + 1):
            v = comb(n, a) * comb(g, l)
            z = n + g + h - a
            for y in range(n - a + h + 1):
                total += Q(v * comb(n - a + h, y) * f, comb(n + g + h, a) * comb(z, y + l)) * T[l].get((k, a, y + l, z - y - l, 0), 0)
    return total


@cache
def colours(k, h, n):
    return ceil(S * sum((v * color(k, g, h, n) for g, v in G.items())))


def blank(t):
    return max(Q(H.cap(16 << t) - (1 << t) // m, 15 << t), Q(1, 2048))


def prim(t):
    return blank(t) if t >= 7 else Q(0)
B = H.B
A = Q(14, 128)
omega = Q(21, 512 * 512)


def hidden(v):
    if v < 16:
        return 0
    return Q(v - 15, 512) * (Q(1, 4 * 14) + Q(1, 512))


def marker(t, wide=False):
    if t == 16:
        return 1
    if t == 17:
        return 2
    if t == 18:
        return 4 if wide else 2
    return 4 if wide else 0


def paths_at(d, silent=False, reserve=False, wide_cap=4, cut=28):
    # Kinds 0,1,2 are live, ordinary arrival and selected silent arrival.
    # Output coordinates are idle, active, live and a special count
    # (new role at 16, active denied A at 24). Reservation mode uses
    # the active and special counts for future returns before 16, then
    # the active count for returns at 16 and special for denied A at 20.

    def exit(t, x, wide=False):
        if cut in (16, 20, 24):
            if d == cut-12:
                return (x, 0, 0, x*marker(t+28-cut,wide))
            if d == cut-8 and t != cut-5:
                return (x, x/512, 0, 0)
            if d >= cut-8:
                return (x, 0, 0, x/512)
            return (x, 0, 0, 0)
        if cut == 12:
            if d == 0:
                return (x, 0, 0, x * marker(t + 16, wide))
            if d == 4 and t == 7:
                return (x, 0, 0, x / 512)
            return (x, x / 512, 0, 0)
        if reserve and d <= 16:
            slot = t - d
            two = wide_cap if wide and slot <= 1 else 2 if slot == 0 else 0
            three = wide_cap if wide and slot >= 1 else 2
            last = marker(t, wide) if d == 16 else three
            return (x, x * two, 0, x * last)
        if reserve and t == 23:
            return (x, 0, 0, x / 512)
        if d == 16:
            return (x, 0, 0, x * marker(t, wide))
        return (x, x / 512 if d == 20 else 0, 0, x / 512 if d == 24 else 0)
    for i in range(4):
        v = d + i
        if not prim(v):
            continue
        x = prim(v) / 2
        yield (1, v, 1 << i, 0, exit(v, x))
        yield (1, v, 0, 1 << i, exit(v, x, True))
        if silent:
            # Silent unit releases earn the same credit as visible visits.
            yield (2, v, 0, 0, exit(v, x))
            if v == cut - 1:
                yield (1, v, 0, 0, (0, 0, x, 0))
            continue
        active = x * R.density(27 - v) if d >= 20 else 0
        active += hidden(v)
        if v == 19:
            active += x / 256
        yield (2, v, 0, 0, (x, active, 0, x * marker(v) if d == 16 else 0))
        if v == cut - 1:
            yield (1, v, 0, 0, (0, 0, x, 0))
    for kind, start, p in [(0, 0, Q(1))] + [(1, i, prim(d + i - 1) / 2) for i in range(4)]:
        if not p:
            continue
        for end in range(start, 5):
            x = p / (1 << (min(4, end + 1) - start))
            test = (1 << end) - (1 << start)
            yield (kind, d + start - 1, 0 if end == 4 else 1 << end, test, (0, 0, x, 0) if end == 4 else exit(d + end, x))


def witness(v, sharp):
    if not sharp:
        return A
    site = Q(1, 1920) if v <= 10 else Q(1, 1024) if v <= 16 else Q(1, 512)
    return site * 4 * Q(13, 2)


def atoms(d, extra, silent=False, sharp=False, reserve=False, wide_cap=4, slots=False, direct=False, cut=28):
    assert not sharp or (silent and not extra)
    name = H.M.U.wordname(d)
    words = B.words(name)
    r = sum(words.values())
    miss = 8 if d == cut - 4 else 0
    if extra and d == 12:
        miss = 8
    if extra and d == 24:
        miss |= 4
    paths = list(paths_at(d, silent, reserve, wide_cap, cut))
    den = lcm(*(Q(x).denominator for *_, vec in paths for x in vec))
    den *= lcm(*(witness(v, sharp).denominator for v in range(7, cut)))
    counts = defaultdict(lambda: [0] * 16)
    hit = [(n, B.hits(name, x)) for x, n in words.items()]
    # F tests direct failure. Flags and prior allow selections in the
    # current and preceding word. Expand 1 - 2f + fZ on eligible slots.
    for F in B.subsets(15 ^ miss):
        for flags in B.subsets(F & 7):
            for prior in range(4 if d else 1):
                allow = prior + 4 * flags
                a = Counter()
                for kind, v, free, test, vec in paths:
                    if free & (F | miss):
                        continue
                    factor = int(kind != 2) + (witness(v, sharp) if not direct and kind and (allow >> (v - d + 1)) & 1 else 0)
                    if not factor:
                        continue
                    for i, x in enumerate(vec):
                        if x:
                            w = int(factor * x * den)
                            mask = test & (F | miss)
                            a[i + 4 * int(bool(kind)), mask] += w
                            if slots and kind:
                                a[i + 8, mask] += w * (1 if v == d + 3 else 2)
                                a[i + 12, mask] += w * (2 if v >= d + 2 else 0)
                shifts = []
                for e in range(4 if d else 1):
                    if e & prior != prior:
                        continue
                    for y in range(4 if d < cut - 4 else 1):
                        if (F ^ flags) & y * 4 != y * 4:
                            continue
                        rem = F ^ flags ^ y * 4
                        w = B.sign(e ^ prior) * B.sign(rem) * (1 << (rem & 7).bit_count())
                        shifts.append((4 * e + y, w))
                for num, hits in hit:
                    vals = [0] * (16 if slots else 8)
                    for (idx, test), w in a.items():
                        vals[idx] += w * (r - hits[test])
                    C = counts[tuple(vals)]
                    for i, z in shifts:
                        C[i] += z * num
    return (r, r * den, [(v, w) for v, w in counts.items() if any(w)])


def mat(worker, d, extra, silent=False, sharp=False, reserve=False, wide_cap=4, direct=False, cut=28):
    r, den, data = atoms(d, extra, silent, sharp, reserve, wide_cap, direct=direct, cut=cut)
    assert cut in (12, 16, 20, 24, 28)
    n = 14 if d < cut - 8 else 11
    print(d, extra, len(data), flush=True)
    print(n, len(data), 3 if d == cut - 12 else n if reserve or d == cut-4 or (cut == 12 and d == 4) else 0, file=worker.stdin)
    for v, w in data:
        print(*v, *w, file=worker.stdin)
    worker.stdin.flush()
    out = defaultdict(list)
    for line in worker.stdout:
        if line == 'end\n':
            return out
        i, l, a, k, x, h, v = map(int, line.split())
        q = r * den ** (l + a)
        out[i // 4, l, a].append((i % 4, k, x, h, (v * S + q - 1) // q))
    raise RuntimeError(worker.wait())


@cache
def settle(k, h, g, u, x):
    v = 0
    for a in range(u + 1):
        for b in range(x + 1):
            v += comb(u, a) * comb(x, b) * (Q(1, 2048) + omega) ** a * (Q(1, 512) + omega) ** b * colours(k + 1, g, h + a + b)
    return ceil(v)


@cache
def sample(u, x, y, g):
    masks = []
    for counts in product(*(range(min(t, 3) + 1) for t in (u, x, y))):
        if sum(counts) + g == 3:
            mult = prod((comb(t, r) for t, r in zip((u, x, y), counts)))
            masks.append((mult, *(t - r for t, r in zip((u, x, y), counts))))
    return masks


@cache
def choices(u, x, y, rates=(4, 4)):
    v = Counter()
    for a0 in range(u + 1):
        for a1 in range(x + 1):
            for a2 in range(y + 1):
                a = a0 + a1 + a2
                v[a, u + x - a0 - a1, y - a2] += comb(u, a0) * comb(x, a1) * comb(y, a2) * rates[0] ** a1 * rates[1] ** a2
    return list(v.items())


def solve(extra, matrices, closing=settle, rates=(4, 4)):
    n = 14 - int(extra)
    st = Counter({(0, l, n - l, 0, 0, 0, int(extra), 0): comb(n, l) * 15 ** (n - l) * S // 16 ** n for l in range(1, n + 1)})
    for d in range(0, 28, 4):
        use = extra and d in (12, 24)
        mat = matrices[d, use]
        terms = Counter()
        for (e, l, u, x, y, z, h, denied), v in st.items():
            for (a, r, t), w in choices(u, x, y, rates):
                terms[e, l, a, r, t, z, h, denied] += w * v
        out = Counter()
        ans = 0
        for (e, l, a, u, x, y, h, denied), v in terms.items():
            for e1, k, r, g, w in mat[e, l, a]:
                val = (v * w + S - 1) // S
                if d == 24:
                    assert not e1
                    ans += val * closing(k, h + r, g + denied, u, x)
                elif d == 16:
                    if g <= 3:
                        out[e1, k, u, x, y, l + a - k - r - g, h + r, g] += val
                else:
                    assert not g or d == 20
                    out[e1, k, u, x, y, l + a - k - r - g, h + r, g] += val
        st = out
        if d == 16:
            st = Counter()
            for (e, l, u, x, y, z, h, g), v in out.items():
                for mult, u0, x0, y0 in sample(u, x, y, g):
                    st[e, l, u0, x0, y0, z, h, 0] += (mult * v + 363) // 364
    scale = P.rows.weight(10, 0) * P.rows.unit_cap(0) * perm(14, 3) * Q(1, 2048 ** 3 * S ** 2)
    return scale * ans * (14 * hidden(16) * A * A if extra else 1)


if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['--silent'])
    silent = bool(sys.argv[1:])
    assert blank(28) == blank(29) == Q(1, 2048)
    for t in range(17, 21):
        for r in (1, 2):
            for g, z in ((0, 1026), (0, 1025), (1, 1028), (1, 1027), (1, 1026)):
                n = 1 << (28 + g - t)
                if marker(t - 1, r == 2) == 0 or (n == 512 and r == 1):
                    for sign in (-1, 1):
                        for y in range(0, 1 << (28 - t), 2):
                            assert (z + (y << g) - sign * r * n) % 2049 >= n
    T = tables()
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / 'pairs')
        src = str(Path(__file__).with_suffix('.cpp'))
        subprocess.run(['c++', '-O3', '-std=c++17', '-isystem', '/opt/homebrew/include', '-L/opt/homebrew/lib', src, '-lgmpxx', '-lgmp', '-o', exe], check=True)
        with P.M.processor(exe) as worker:
            matrices = {(d, x): mat(worker, d, x, silent) for d in range(0, 28, 4) for x in ([False, True] if not silent and d in (12, 24) else [False])}
    # One center surviving the whole word has no selectable inner.
    for (d, extra), matrix in matrices.items():
        mask = 12 if d == 24 and extra else 8 if d == 24 or extra else 0
        exact = R.X.ranks(H.M.U.wordname(d), 1, 0)[mask][1]
        assert sum(w for e, k, x, g, w in matrix[0, 1, 0] if not e and k == 1) == ceil(S * exact)
    regular = solve(False, matrices)
    double = 0 if silent else solve(True, matrices)
    print('regular', float(regular), 'two silent', float(double))
    print('total', ceil((regular + double) * 2 ** 32), float(regular + double))
