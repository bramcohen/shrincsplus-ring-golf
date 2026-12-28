"""Replay the D1 area lane and path budgets. See Uniform2754WorkerThreeD1Schedule2752.md."""
import argparse
import csv
import hashlib
import json
import math
import subprocess
import sys
import tempfile
from ast import literal_eval
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
for folder in ("tools", "generators", "generators/AreaForward", "docs/reduction/scripts"):
    sys.path.insert(0, str(ROOT / folder))

import sweep_gen as sg
from AreaBlocksCost import checked, gaps, model
from incomplete_projection import corrections, window
from deep_shapes import cap
from incomplete_path_discount_check import stored

LONG = dict(w=104, S=20, bits=57, shift=24, work=70, len=24, Q=16384, m=0)
SHORT = dict(w=120, S=17, bits=68, shift=32, work=78, len=24, Q=16384, m=0)


def schedule(L):
    h = 10 - (L-1).bit_length()
    base = {7: 1043905 if L == 7 else 1047991, 6: 1081258, 5: 1169118, 4: 1366838}
    return h, F(base[h], 1000000), 6 if L == 7 else 5


def template(L):
    return SHORT if L <= 8 else LONG


def block(L):
    return 2 if L <= 8 else 8 if L <= 16 else 16


def lanes():
    for L in range(7, 37):
        h, b, p = schedule(L)
        for tag, d in (("X0", 1000000), ("X2", 5)):
            yield dict(L=L, h=h, p=p, base=[b.numerator, b.denominator], x=[1, d], tag=tag)


def export(folder):
    """The standard gen_all table and four side_gen inputs with different D."""
    folder.mkdir(parents=True, exist_ok=True)
    long = []
    for lane in lanes():
        L, h, tag = lane["L"], lane["h"], lane["tag"]
        if L > 8:
            long.append(lane)
            continue
        name = f"L{L}H{h}{tag}"
        data = dict(SHORT, Lreal=L, h=h, p=lane["p"], D=block(L),
                    lane={"base": lane["base"], "x": lane["x"]},
                    prefix=f"Uniform2754IncompleteAreaFwd{name}",
                    ns=f"Uniform2754.AreaFwd.{name}")
        (folder/f"{name}.json").write_text(json.dumps(data, indent=2)+"\n")
    (folder/"long.json").write_text(json.dumps(dict(template=LONG, lanes=long), indent=2)+"\n")


def guards(P):
    """The coefficient and static bounds of Sw.check and the Sw.Good fields."""
    S, D, w = P["S"], P["D"], P["w"]
    shift, work, length = P["shift"], P["work"], P["len"]
    assert 17 <= w and S > 0 and 0 < D <= 16 and D*(2048//D + S + 1) <= 4098
    assert P["L"] > 0 and P["Q"] > 0 and P["bits"] <= work
    assert max(work+22, work+10+shift, length) <= w and P["m"] == 0
    for j in range(11):
        bound = 0
        for i in range(P["h"]):
            I, E = P["I"][j][i], P["E"][j][i]
            assert E <= I and P["L"] << i <= 2048
            bound += ((P["L"] << i)+1)*(sg.quot(j, i)+1)*(I+E)
        assert bound < 1 << w
    for e in range(2048):
        a, d = sg.base(*sg.decode(e), P["p"])
        c1 = sg.upw(a << shift, d)
        c2 = sg.upw(a << shift, d*P["Q"])
        assert c1 + c2*((1 << length)-1) <= 1 << (shift+10)


def sweep(lane):
    """Match gen_all.py and side_gen.py, including the final partial group."""
    L, h = lane["L"], lane["h"]
    D = block(L)
    I, E = sg.nodeTables(F(*lane["base"]), lane["p"], F(*lane["x"]), h, template(L)["Q"])
    P = dict(template(L), L=L+D-1, h=h, p=lane["p"], I=I, E=E, D=D)
    guards(P)
    step = D*P["S"]
    sides = []
    peak = calls = 0
    for g in (L-1, L):
        side = []
        for y in range(0, 2049-L, step):
            top = min(2048, y+step)-1
            ok, out, mx = sg.run(dict(P, g=g, Y0=y, top=top))
            if not ok or len(out) != top+1-y:
                raise ValueError((lane, g, y, mx))
            peak = max(peak, mx)
            calls += 1
            side.extend(reversed(out))
        assert len(side) >= 2049-L
        sides.append(side[:2049-L])
    N = sum(a*b for a, b in zip(sides[0], reversed(sides[1]), strict=True))
    return N, peak, calls


@cache
def levels(q):
    source = (ROOT/"src/Uniform2754IncompletePhaseLossData.lean").read_text()
    a = source.split(f"def T{q} : List (List ℕ) :=")[1].split("]]")[0]
    return literal_eval(a.strip()+"]]")


@cache
def residual(q, t, w):
    """PhaseLoss.tightD at the shifted date, with the closed frontier at 46."""
    if t == 46:
        return 0
    ans = cap(q, t, w)
    if t == 45:
        return ans
    ans = min(ans, levels(q)[t-1][0])
    if w*2 <= 2049:
        ans = min(ans, (q+residual(q, t+1, w*2))//2)
    return ans



def up_root(n, x):
    """Terminal.grid.up n x, by a bracket on its numerator."""
    if n == 0:
        return F(0)
    grid = 2**192
    if n == 8:
        grid = 2**128-59 if x <= 1 else 2**64
    y = ceil(x * grid**n)
    lo, hi = 0, 1 << ((y.bit_length()+n-1)//n)
    while lo < hi:
        mid = (lo+hi)//2
        if mid**n >= y:
            hi = mid
        else:
            lo = mid+1
    assert lo**n >= y and (lo == 0 or (lo-1)**n < y)
    return F(lo, grid)


@cache
def label(r, i):
    return up_root(r, F((2**i-1)**max(r-1, 0)))


def coordinate(lane, N, r):
    """Return a checked ceiling at 384 fractional bits, before putting back B^residual."""
    L, h = lane["L"], lane["h"]
    b, p, x = F(*lane["base"]), F(lane["p"], 1000), F(*lane["x"])
    assert b >= 1 and x > 0 and p > 0
    factor = F(N, 1 << (2*template(L)["bits"])) / (x**r * b**(L << h))
    num, den = factor.numerator << 384, factor.denominator
    for i in range(h):
        e = b**(1 << (h-i-1))
        marker = 1 + x*label(r, i)
        for z, count in ((e, 2), (e*e, (L << i)-1)):
            fee = 1 + p*(z-1)*marker
            num *= fee.numerator**count
            den *= fee.denominator**count
    word = -(-num//den)
    assert (word-1)*den < num <= word*den
    return word


def coordinates(ns):
    rows = {}
    for lane in lanes():
        L, tag = lane["L"], lane["tag"]
        if tag == "X0":
            rows[L] = [coordinate(lane, ns[L, tag], 0), 0]
        else:
            rows[L].extend(coordinate(lane, ns[L, tag], r) for r in range(2, 29))
    return rows


def route_word(coords, q, t, L, rates):
    """Evaluate the upper dot for a nonnegative rational rate vector in root order."""
    assert len(rates) == q+1 and rates[1] == 0 and all(a >= 0 for a in rates)
    h, b, _ = schedule(L)
    assert h == min(35-t, 10-(L-1).bit_length())
    d = residual(q, t+11+h, L << h)
    assert d <= L << h
    scaled = sum(a*c for a, c in zip(rates, coords[L])) * b**d / 2**(384-252)
    ad = ceil(scaled)
    assert ad-1 < scaled <= ad
    return ad


def dots(coords):
    """Evaluate the path alternative for every (q,t,L), including redundant short lengths."""
    gap = gaps()
    for q in range(4, 29):
        path = stored("PL"+str(q))
        for t in range(2, 29):
            for L in range(7, gap(q, t+11)+1):
                if L <= 8 and q <= L:
                    continue
                yield q, t, L, route_word(coords, q, t, L, [path[t-1]] + [0]*q)


PRICES = (5, 7, 9, 11)
NODES = ((0, 8), (40, 4), (120, 6), (200, 8))


def old_sides(folder):
    """Same binary64 reference as AreaBlocksCost. Only its first column of prices is used."""
    binary = folder/"old"
    source = ROOT/"docs/reduction/scripts/AreaBlocksModel.cpp"
    subprocess.run(["clang++", "-std=c++17", "-O3", str(source), "-o", str(binary)], check=True)
    old = {}
    for m in range(6):
        for p in PRICES:
            for x, e in NODES:
                args = [p/1000, 0, 0, 5, 36, 11, m, 24, x/1000, e/8, 16]
                prices = model(str(binary), args)
                for L, (price, _) in prices.items():
                    old[m, p, x, L] = price
    return old


def reference(old, m, p, L, r):
    if r == 0:
        return old[m, p, 0, L]
    assert r >= 2
    a, b, w = (40, 120, (4-r)/r) if r < 4 else (120, 200, 4/r)
    left = old[m, p, a, L]*(1000/a)**r
    right = old[m, p, b, L]*(1000/b)**r
    assert min(left, right) > 0
    return left**w * right**(1-w)


def projection(q, t, b):
    reach = {t: F(1)}
    for r in range(t+1, b):
        reach[r] = min(reach[r-h]*min(1, F(q+window(q, r, 2**h), 2**h))
                       for h in range(1, min(11, r-t)+1))
    return min(reach[r]*F(2049, 2**min(11, b-r)) for r in reach)


def compare_loads():
    small, large = stored("PL8"), stored("PL9")
    for t in range(2, 29):
        assert small[t-1] <= large[t-1]
        for b in (28, 32, 36, 40, 44):
            if b >= t+14 and (b != 40 or t <= 23):
                assert projection(8, t, b) <= projection(9, t, b)


def row_data(moments, bookings):
    with open(checked(bookings, "rows")) as f:
        tail = {(int(a["width"]), int(a["q"]), int(a["t"])): float(a["tail"])
                for a in csv.DictReader(f)}
    premiums = {}
    with open(checked(moments, "moments")) as f:
        for row in csv.DictReader(f):
            u, q, t = (int(row[key]) for key in ("width", "q", "t"))
            if 8 <= q <= 28 and 2 <= t <= 28:
                values = [float(row[f"A{i}"])*1.000002 + 2**-550 for i in range(q+1)]
                premiums[u, q, t] = {p: max(v*(1000/p)**i for i, v in enumerate(values))
                                     for p in (*PRICES, 6)}
    assert len(premiums) == 21*27*3
    return tail, premiums


def estimate(coords, old, moments, bookings, output=None):
    """Positive dot comparison with the historical L>=9 tail. Forecast only."""
    gap = gaps()
    phase = corrections()
    tail, prem = row_data(moments, bookings)
    rounding = 30 * sum(max(row[5], row[6]) for row in prem.values()) * 11/8 / 2**252
    assert rounding < 3e-34
    allowance = {}
    sums = [0.]*4
    ref = cache(lambda m, p, L, r: reference(old, m, p, L, r))
    for (u, q, t), prices in prem.items():
        Q = max(q, 9)
        assert 9 <= gap(Q, t+11) <= 36
        m = min(5, max(0, 11-(u.bit_length()-1)-t))
        bill = tail[u, Q, t] * float(phase[Q, t]) * 11/8
        ratios = [0.]*4
        for L in range(7, gap(q, t+11)+1):
            if L <= 8 and (q <= L or (q+2)*(2*L-1+2**(12-m)) < 2048-L):
                continue
            h, b, p = schedule(L)
            d = residual(q, t+11+h, L << h)
            A = max(L, 9)
            H = schedule(A)[0]
            D = residual(Q, t+11+H, A << H)
            factor = float(b)**d * prices[p] / (2**384 * math.exp(5*D/2**H))
            group = 0 if q == 8 else min(L-6, 3)
            for r in [0, *range(2, q+1)]:
                den = min(ref(m, j, A, r)*prem[u, Q, t][j] for j in PRICES)
                ratios[group] = max(ratios[group], factor*coords[L][r]/den)
        if any(ratios):
            allowance[u, q, t] = 100*(ceil(bill*sum(ratios)*10**6)+1)
        for i, value in enumerate(ratios):
            sums[i] += bill*value
    print("Forecast µG (7 at q=8, remaining 7, 8, longer)", *(f"{v:.8f}" for v in sums))
    print("Total µG", f"{sum(sums):.8f}")
    if sum(sums) + rounding >= 33:
        raise ValueError("area forecast exceeds allocation")
    targets(allowance, output)
    return sums


def targets(allowance, output):
    """Add the forecast allowances to the original D1 cells, in 10^-8 µG."""
    source = (ROOT/"src/Uniform2754IncompleteD1Cells.lean").read_text()
    body = source.split("([[],")[1].split("]] : List")[0]
    cells = literal_eval("[[],"+"\n".join(line.split("--")[0] for line in body.splitlines())+"]]")
    rows = []
    for q in range(4, 29):
        assert len(cells[q-1]) == 81
        for t in range(2, 29):
            for k in range(3):
                extra = allowance.get((16 << k, q, t), 0)
                target = cells[q-1][3*(t-2)+k]+extra
                rows.append((q, t, k, extra, target))
    area = sum(r[3] for r in rows)
    total = sum(r[4] for r in rows)
    assert area == sum(allowance.values()) and total-area == 50759109631
    assert area <= 33*10**8 and total <= 54113*10**6
    print("area ticks", area, "joint ticks", total, "rows", digest(rows))
    if output:
        with output.open("w", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(["q", "t", "k", "area", "target"])
            writer.writerows(rows)


def digest(rows):
    data = "".join(" ".join(map(str, row))+"\n" for row in rows)
    return hashlib.sha256(data.encode()).hexdigest()


def summarize(ns, peak, calls):
    print("lanes", len(ns), "sweeps", calls, "peak", peak)
    print("caps", digest((L, tag, n) for (L, tag), n in ns.items()))
    coords = coordinates(ns)
    print("coordinates", digest((L, *v) for L, v in coords.items()))
    compare_loads()
    words = list(dots(coords))
    print("path dots", len(words), "largest", max(words, key=lambda r: r[-1]))
    print("words", digest(words))
    return coords


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write generator inputs and exit")
    parser.add_argument("--forecast", nargs=2, metavar=("MOMENTS", "BOOKINGS"))
    parser.add_argument("--targets", type=Path, help="export forecast cell targets as CSV")
    args = parser.parse_args()
    if args.targets and not args.forecast:
        parser.error("--targets requires --forecast")
    if args.export:
        export(args.export)
        return
    ns = {}
    peak = calls = 0
    for lane in lanes():
        n, mx, count = sweep(lane)
        ns[lane["L"], lane["tag"]] = n
        peak = max(peak, mx)
        calls += count
    coords = summarize(ns, peak, calls)
    if args.forecast:
        with tempfile.TemporaryDirectory() as folder:
            estimate(coords, old_sides(Path(folder)), *args.forecast, args.targets)


if __name__ == "__main__":
    main()
