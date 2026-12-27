"""Recompute the 84 ordinary prices at 5713. Python 3.11+, standard library.

Read only the pinned public Lean sources. No page exports or Python generators.
The Product calculation follows edges from supported roots. It does not check
the separate physical comparison attaching those roots to the game.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import subprocess


if not __debug__:
    raise SystemExit("Run without -O so that all arithmetic checks are active.")

PIN = "3390f1afff8a834cf55985b1b34b1698c4912c1e"
ROOT = Path(__file__).resolve().parents[3]
PRODUCT = {(q, 16) for q in range(6, 28)} | {(q, 32) for q in range(9, 27)}
GRID = {(q, u) for q in range(1, 29) for u in (16, 32, 64)}
ALIGNED = GRID - PRODUCT


def source(name):
    file = f"{PIN}:src/{name}.lean"
    return subprocess.check_output(["git", "show", file], cwd=ROOT, text=True)


def page(name):
    return source("Uniform2752FinalPProduct" + name)


def ceildiv(n, d):
    return (n + d - 1) // d


def unique(entries):
    out = {}
    for key, value in entries:
        assert key not in out
        out[key] = value
    return out


def numbers(pattern, text):
    return (tuple(map(int, row)) for row in re.findall(pattern, text))


def cell_inputs(q, u, text):
    """Integer radii, quota triples and scalar roots in Cell<q>_<u>Defs."""
    label = f"{q}_{u}"
    if q == 6:
        rows = re.findall(r"\| (\d+), (\d+), (\d+) => (0x[\da-f]+)", text)
        rad = unique(((int(j), int(k), int(m)), int(v, 16)) for j, k, m, v in rows)
    else:
        body = text.split(f"def rawRad{label} ", 1)[1].split(f"def radLeaf{label} ", 1)[0]
        rad = {}
        for line in body.splitlines():
            if match := re.fullmatch(r"  \| (\d+) =>", line):
                j = int(match[1])
            elif match := re.fullmatch(r"      \| (\d+) =>", line):
                k = int(match[1])
            elif match := re.fullmatch(r"          \| (\d+) => (0x[\da-f]+)", line):
                key = (j, k, int(match[1]))
                assert key not in rad
                rad[key] = int(match[2], 16)
        assert len(rad) == body.count("0x")
    assert rad and all(j <= 10 and k <= 8 and m <= q-k < 32 for j, k, m in rad)
    body = text.split(f"def quota{label} ", 1)[1].split("  | _", 1)[0]
    quota = unique((int(h), list(numbers(r"\((\d+), *(\d+), *(\d+)\)", terms)))
                   for h, terms in re.findall(r"\| (\d+) => \[([^\]]*)\]", body))
    assert quota.keys() == set(range(q+1))
    for terms in quota.values():
        assert sum(Q(n, d) for _, n, d in terms) == 1
        assert all(0 <= shift <= 3 and n > 0 for shift, n, _ in terms)
    scalar = {}
    if q >= 9:
        body = text.split(f"def scalar0_{label} ", 1)[1].split("  | _", 1)[0]
        scalar = unique((int(k), int(v, 16)) for k, v in re.findall(r"\| (\d+) => (0x[\da-f]+)", body))
    assert scalar.keys() == set(range(9, q+1))
    return rad, quota, scalar


def edge(packed):
    """unpackCompactEdge, with slot zero flat and slots 1..20 shifted."""
    a, b = packed % 16, (packed >> 4) % 16
    mask, words = (packed >> 8) % 2**21, packed >> 29
    weights = {}
    for i in range(21):
        if (mask >> i) & 1:
            words, weights[i] = divmod(words, 2**60)
    assert not words
    total = sum(weights.values())
    flat = weights.pop(0, 0)
    return a, b, total, flat, tuple((i-1, wt) for i, wt in weights.items())


def edge_bank(text):
    rows = re.findall(r"\| (\d+), (\d+), (\d+), (\d+) => \[([^]]*)\]", text)
    return unique(((int(sh), int(role), int(k), int(m)),
                   tuple(edge(int(v, 16)) for v in re.findall(r"0x[\da-f]+", body)))
                  for sh, role, k, m, body in rows)


def guard_inputs(text):
    body = text.split("def guardMean", 1)[1].split("def guardHist", 1)[0]
    mean = unique(((k, t), (a, b)) for k, t, a, b in numbers(r"\| (\d+), (\d+) => \((\d+), (\d+)\)", body))
    hist = {}
    for k, t, den, terms in re.findall(r"\| (\d+), (\d+) => some \((\d+), \[([^]]*)\]\)", text):
        row = tuple(numbers(r"\((\d+), *(\d+)\)", terms))
        assert sum(c for x, c in row) == int(den)
        hist[int(k), int(t)] = (int(den), row)
    assert len(mean) == 16 and set(hist) == {(1, 0), (1, 1), (2, 0)}
    return mean, hist


def guard_fees(q, mean, hist, base):
    """The five terminal values at every (k, r), rounded up at 244 bits."""
    def value(k, r, t):
        a, b = mean.get((k, t), (1, 1))
        if not k or not r:
            return ceildiv(a << 244, b)
        p, d = k * base.numerator << r, q * base.denominator
        if (k, t) in hist:
            den, row = hist[k, t]
            y = p * 1020
            num = sum(c * ((x*d)**2 if x*d <= 2*y else 4*y*(x*d-y)) for x, c in row)
            return ceildiv(num << 244, den * 4*p*d * 1020**2)
        f = d*d if d <= 2*p else 4*p*(d-p)
        return ceildiv(a*f << 244, b*4*p*d)
    return [[tuple(value(k, r, t) for t in range(5)) for r in range(49)]
            for k in range(min(q, 8)+1)]


@cache
def arrivals(h, w, free):
    a, b, c, d, e = 1, 0, 0, 0, 0
    for p in (1920,)*h + (480,)*w + (240,)*free:
        t = 79872-p
        a, b, c, d, e = t*a, p*a+t*b, p*b+t*c, p*c+t*d, p*d+79872*e
    return a, b, c, d, e


def check_tree(text, name, prefix, suffix, kind, leaf, depth, width):
    """Check all slices in low-bit-first order, including their wiring."""
    def tree(start, step):
        if step == width:
            node = f"{prefix}_{start}{suffix}"
            decl = f"def {node} : {kind} := eval% {kind}.build {leaf} {depth} {start} {width}"
            assert decl + "\n" in text, node
            return node
        return f"(.bit {tree(start, 2*step)} {tree(start+step, 2*step)})"
    assert f"def {name} : {kind} := {tree(0, 1)}\n" in text, name


def check_guards(dispatch):
    """Match the actual offer and guard branches to the model hypotheses."""
    cases = source("Uniform2752QuietCellBankAll").split("theorem cell_guards_bank :", 1)[1]
    cases = cases.split(":=", 1)[0].split("∧")
    assert len(cases) == 39
    guards = {case.strip() for case in cases}
    offers = dispatch.split("def productExactOffers ", 1)[1].split("def productGuard ", 1)[0]
    table = dispatch.split("def productGuard ", 1)[1].split("def productScalar0 ", 1)[0]
    for q, u in sorted(PRODUCT):
        name = f"{q}_{u}"
        prefix = f"| {int(u == 32)}, {q-1} => Cell{name}."
        assert f"{prefix}Oe{name}\n" in offers
        assert f"{prefix}G{name}\n" in table
        if q == 6:
            assert "def Oe6_16 : ExactOffers where" in page("Cell6_16V2")
            assert "G6_16 s r = guardOf 6 (buildGuardFeeBank 6) s r" in page("Cell6_16Guard")
            assert "theorem model_bank_6_16 " in page("ModelCongr")
        else:
            guards.remove(f"Cell{name}.G{name} = bankG {q}")
    assert not guards


def check_page(q, u, text, dispatch, quota):
    """Check the dispatch and each of the twelve banks in the selected page."""
    name = f"{q}_{u}"
    prefix = f"| {int(u == 32)}, {q-1} => Cell{name}."
    assert f"{prefix}V{name}\n" in dispatch
    if q >= 9:
        assert f"{prefix}scalar0_{name}\n" in dispatch
    if q == 6:
        check_tree(text, "gBank6_16", "gSub", "_6_16", "NatBank", "guardFeeLeaf6", 6, 32)
        check_tree(text, "eBank6_16", "eSub", "_6_16", "EdgeBank", "rankGroupLeaf6_16", 3, 64)
        guard = "buildGuardBank6 stateByRank6 gBank6_16"
        step = "buildStepBank6 stateByRank6 eBank6_16"
    else:
        check_tree(text, f"radBank{name}", "radSub", "", "NatBank", f"radLeaf{name}", 8, 16)
        cap = min(q, 9)
        mask = sum(1 << v for v in {e[0] for terms in quota.values() for e in terms})
        assert f"abbrev stateBankCell : NatBank := stateByRank{cap}\n" in text
        assert f"def V{name} : ChainDetailed.Page := pageOf {q} {cap} bankAt{name}\n" in text
        guard = f"buildGuardBank {q} {cap} stateBankCell gBankQ{q}"
        step = f"buildStepBankFast {q} {u} {cap} {mask} rad{name} quota{name} stateBankCell sharedEBank"
    links = text.split(f"def bankAt{name} ", 1)[1].split("\n\n", 1)[0]
    flat = " ".join(text.split())
    for j in range(12):
        value = f"bank{j}_{name}"
        assert f"| {j if j < 11 else '_'} => {value}" in links
        if j == 11:
            call = f"{guard} padLoOnes padHiOnes"
        else:
            call = f"{step} panelOnes panelMask outPanelMask round68 padLoOnes padHiOnes {j} bank{j+1}_{name}"
        assert f"def {value} : PairBank := eval% {call} " in flat, value


def check_edges(bank):
    bound = {0: 8, 1: 8, 2: 8, 4: 9, 5: 9}
    for (shape, role, k, m), group in bank.items():
        assert role < 3 and k+m <= 8 and m <= 4
        for a, b, _, _, steps in group:
            assert a+b <= k+m
            assert all(-4 <= index-4 <= bound[shape] for index, _ in steps)


@cache
def selection(u, j, n, w):
    if j == 0:
        a, b = 0, 1
    elif j < 5:
        b = (1, 1, 1, 2, 32)[j] * (u-1)
        a = b+1
    else:
        a, b = 1, 1
    p = [1]
    for x, y in [(1, 2)]*w + [(b, a)]*(n-w):
        p = [x*l + y*r for l, r in zip(p + [0], [0] + p)]
    return a, b, p, b**(n-w)


def offers(q, u, rad, quota, j, k, x, y, h, w):
    n = q-k-x-y-h
    a, b, poly, den = selection(u, j, n, w)
    lost, terms = 0, []
    for t, z in enumerate(poly):
        if not z:
            continue
        for l in range(h+1):
            m, rem = t+l, h-l
            mult = z*comb(h, l)
            if k+m > 8 or m > 4 or q-n+t > 9:
                lost += mult * 400**l * 111**rem * rad.get((j, k, m), 0)
                continue
            if (t, l) == (1, 0):
                raw = ((0, (n-w)*a*40, b*39), (1, w*a*40, b*39))
            else:
                scale = 4**l if l >= 2 else 1
                raw = ((2 if l == 1 else 0, mult*40**m*scale, den*39**m),)
            bound = min(q, 9)-k-x-y-m
            if 3 <= j <= 9 and 0 < rem < bound:
                chord = ((0, bound-rem, bound), (bound, rem, bound))
            else:
                chord = ((rem, 1, 1),)
            mix = quota[min(q, q-n+w+t)] if j == 3 else ((0, 1, 1),)
            for role, r, s in raw:
                if r:
                    for older, c, d in chord:
                        for shift, e, f in mix:
                            terms.append((m, role, older, shift, ceildiv(r*c*e << 20, s*d*f)))
    pay = ceildiv(lost * 40**n * 111**(2*(x+y)),
                  den * 100**(h+2*(x+y)) * 39**n << (4+12*j))
    return pay, terms


BITS = 144
SLOT = (1 << BITS) - 1
PANEL = (1 << (48 * BITS)) - 1
ONES = PANEL // SLOT
ROUND = ((1 << 68)-1) * ONES
KEEP = ((1 << 76)-1) * ONES
LOW = ((1 << (4 * BITS))-1) // SLOT
HIGH = (((1 << (20 * BITS))-1) // SLOT) << (52 * BITS)


def padded(top, panel):
    high = panel >> (47 * BITS)
    assert 0 <= high <= top < 2**76
    return top, LOW*top + (panel << (4 * BITS)) + HIGH*high


def root_lanes(q, u, rad, quota, edges, fees):
    """The bank recurrence with common 144-bit fields, including the first discard."""
    cap = min(q, 9)
    stats = Counter()

    @cache
    def contract(j, k, x, y, m, role, older, shift):
        assert m <= 4 and k+m <= 8 and k+x+y+m+older <= cap
        assert role < 3 and (m or not role) and (j == 3 or not shift)
        if j == 0:
            assert k and not x+y+m+role+older
            shape = 0
        elif j == 1:
            assert not older+role
            shape = 1 if u == 16 else 2
        else:
            assert j != 2 or role != 1
            assert not 3 <= j <= 9 or older in (0, cap-k-x-y-m)
            shape = 4 if j <= 7 else 5
        top = panel = 0
        for a, b, total, flat, steps in edges.get((shape, role, k, m), ()):
            assert a+b <= k+m
            v, pad = visit(j+1, k+m-a-b, y+b, a, x, older)
            top += total*v
            panel += flat*v*ONES
            for index, price in steps:
                panel += price * ((pad >> (BITS * (index+shift))) & PANEL)
        return top, panel

    @cache
    def visit(j, k, x, y, h, w):
        n = q-k-x-y-h
        assert k <= 8 and k+x+y+h+w <= cap
        assert j != 0 or (k and not x+y+h+w)
        assert j != 1 or not h+w
        assert j != 2 or not w
        assert not 4 <= j <= 10 or w in (0, cap-k-x-y-h)
        stats["states"] += 1
        if j == 11:
            counts = arrivals(h, w, n-w)
            den = 79872**(n+h) << 204
            vec = [ceildiv(sum(c*v for c, v in zip(counts, row)), den) for row in fees[k]]
            assert max(vec) == vec[0]
            return padded(vec[0], sum(v << (BITS*r) for r, v in enumerate(vec[1:])))
        pay, terms = offers(q, u, rad, quota, j, k, x, y, h, w)
        stats["terms"] += len(terms)
        top, panel = pay, pay*ONES
        for m, role, older, shift, wt in terms:
            a, b = contract(j, k, x, y, m, role, older, shift)
            top += wt*a
            panel += wt*b
        # Every child lane is at most its lane zero. Thus every pre-round
        # field is at most top. No carry between fields, including rounding.
        assert top + 2**68 <= 2**BITS
        stats["bits"] = max(stats["bits"], top.bit_length())
        return padded(ceildiv(top, 2**68), ((panel+ROUND) >> 68) & KEEP)

    roots = []
    for k in range(1, min(q, 8)+1):
        top, pad = visit(0, k, 0, 0, 0, 0)
        roots.append([top] + [(pad >> ((r+3)*BITS)) & SLOT for r in range(1, 49)])
    contract.cache_clear()
    visit.cache_clear()
    return roots, stats


def replay():
    common = page("CellCommon")
    g = guard_inputs(common)
    base = Q(int(re.search(r"guardBase1Num : ℕ := (\d+)", common)[1]),
             int(re.search(r"guardBase1Den : ℕ := (\d+)", common)[1]))
    dispatch = page("CellsAll")
    check_guards(dispatch)
    e = page("EBankDefs")
    check_tree(e, "sharedEBank", "eSub", "", "EdgeBank", "sharedRankGroupLeaf", 3, 128)
    shared = edge_bank(e)
    check_edges(shared)
    assert len(shared) == 234
    fees = {}
    for q, u in sorted(PRODUCT):
        text = page(f"Cell{q}_{u}Defs")
        rad, quota, scalar = cell_inputs(q, u, text)
        check_page(q, u, text, dispatch, quota)
        edges = shared
        if q == 6:
            assert guard_inputs(text) == g
            assert Q(int(re.search(r"guardBaseNum6 : ℕ := (\d+)", text)[1]),
                     int(re.search(r"guardBaseDen6 : ℕ := (\d+)", text)[1])) == base/q
            edges = edge_bank(text)
            assert len(edges) == 129
            check_edges(edges)
        if q not in fees:
            if q != 6:
                check_tree(page(f"GBankQ{q}Defs"), f"gBankQ{q}", "gSub", "", "NatBank",
                           f"(guardFeeLeaf {q})", 7, 32)
            fees[q] = guard_fees(q, *g, base)
        lanes, stats = root_lanes(q, u, rad, quota, edges, fees[q])
        lanes.extend([scalar[k]] for k in range(9, q+1))
        yield (q, u), lanes, stats


def weights():
    """10^6 * (5713/4002) * commonPrice * unitCap at each (load, width)."""
    text = source("Alias29Pooled")
    z = 2**18 * 4992 * 2160
    zm = z - (36*614407 + 512*36*82 + 512*4992*6*2)
    assert zm == 2826571050756
    acc = Q(z * 2**52 * 255**15 * (2**62 // 255**6) * 5713, 2**256)
    out = {}
    for k, (n, a) in enumerate(((960*312, 745), (960*100+32*312, 820), (32*100, 828))):
        row, = re.findall(rf"if k = {k} then \[([\d, ]+)\]", text)
        bank = list(map(int, row.split(",")))
        assert len(bank) == 99 and not bank[0]
        for q in range(1, 29):
            price = Q(2**18 * n * bank[q], 2**200)
            cap = acc * 2**127 * Q(a, 29*zm)
            out[q, 16 << k] = 10**6 * price * cap
    assert out.keys() == GRID and min(out.values()) > 0
    return out


def literal_rows():
    text = source("Alias29CostLiteral")
    rows = {}
    for k, i, a, d in numbers(r"\| (\d+),(\d+) => \((\d+),(\d+)\)", text):
        q, u = i+1, 16 << k
        assert (q, u) not in rows and 0 <= d <= a
        den = u**q << 192
        mean, fee = Q(a, den), Q(d, den)
        rows[q, u] = mean, fee, min(mean/2, fee)
    assert rows.keys() == GRID
    return rows


def envelope(u, values):
    def phi(d):
        if u == 16:
            return values[16-d]
        return (15*values[16-d] + 67*values[17-d])/82
    return [phi(d)/(2-Q(1, 2**d)) for d in range(16)] + [values[0]/2]


def product_row(q, u, roots):
    # wRoot times LRootGe9. The factors u and 1/u cancel on both branches.
    assert len(roots) == q
    values = [Q(0)]*18
    separate = Q(0)
    for k, raw in enumerate(roots, 1):
        p = Q(comb(q, k)*(u-1)**(q-k), u**q)
        if k <= 8:
            assert len(raw) == 49 and raw == sorted(raw, reverse=True)
            row = [p*v/(Q(40, 39)**(q-k)*2**172) for v in raw[:18]]
        else:
            assert len(raw) == 1
            row = [p*raw[0]/2**244]*18
        separate += min(envelope(u, row))
        values = [x+y for x, y in zip(values, row, strict=True)]
    choices = envelope(u, values)
    best = min(choices)
    assert separate <= best <= choices[2]
    return (values[0], choices[0], best), choices.index(best), choices[2], separate


def serialize(rows):
    return "".join(" ".join(map(str, (*key, *rows[key]))) + "\n"
                   for key in sorted(rows)).encode("ascii")


def decimal(x, up=True):
    n = (ceildiv(x.numerator*10**9, x.denominator) if up
         else x.numerator*10**9 // x.denominator)
    return f"{n//10**9}.{n%10**9:09d}"


def totals(rows, weights):
    return tuple(sum(weights[key]*row[j] for key, row in rows.items()) for j in range(3))


def report(products, fixed, separate, cuts, details):
    price = weights()
    lit = literal_rows()
    exterior = {key: lit[key] for key in ALIGNED}
    assert products.keys() == fixed.keys() == separate.keys() == cuts.keys() == PRODUCT
    assert len(products) == 40 and len(exterior) == 44
    assert any(separate[key] < products[key][2] for key in products)
    assert all(fixed[key][:2] == products[key][:2] for key in PRODUCT)
    short = {(q, 16) for q in range(9, 28)} | {(q, 32) for q in range(12, 26)}
    savings = {key: price[key]*(lit[key][2]-products[key][2]) for key in PRODUCT}
    best = sorted(PRODUCT, key=savings.get, reverse=True)
    assert set(best[:33]) == short and savings[best[32]] > savings[best[33]] > 0
    diag_cap = Q(36*19573, 100)
    first32 = sum(price[k]*lit[k][2] for k in GRID) - sum(savings[k] for k in best[:32])
    assert first32 > diag_cap

    def grid(chosen, data):
        return {key: (data if key in chosen else lit)[key] for key in GRID}

    old = sum(price[k]*separate[k] for k in PRODUCT)
    new = totals(products, price)[2]
    print("Product diag, separate minima (diagnostic)", decimal(old))
    print("extra for a common choice in each cell", decimal(new-old))
    print("common choices (width, d, cells)", sorted((*k, n) for k, n in Counter(cuts.values()).items()))
    print("least possible diag with at most 32 Product cells, rounded down", decimal(first32, False))
    for label, rows in (("44 literal", exterior), ("40 Product", products),
                        ("84 common", grid(PRODUCT, products)),
                        ("84 fixed d=2", grid(PRODUCT, fixed)),
                        ("33 plus 51", grid(short, products)),
                        ("33 plus 51 fixed d=2", grid(short, fixed))):
        m, f, d = totals(rows, price)
        print(label, *(decimal(x) for x in (m, f, d)))
        if len(rows) == 84:
            bills = m+9712, f+9712+Q(30980811, 151000000), d
            assert all(x < cap for x, cap in zip(bills, (40000, 19573, diag_cap)))
            print("  with repair allowance and reserve", *(decimal(x) for x in bills))
    data = serialize(grid(PRODUCT, products))
    checksum = sha256(data).hexdigest()
    assert checksum == "5156214cb9d03ee1bd81d2598fe22d101051c8c452e0737b18d7f15debd92f9b"
    print("SHA256, unweighted 84 rows", checksum)
    if details:
        print(data.decode("ascii"), end="")


def run(details=False):
    products, fixed, separate, cuts = {}, {}, {}, {}
    total = Counter()
    bits = 0
    digest = sha256()
    for key, roots, stats in replay():
        q, u = key
        total.update(stats)
        bits = max(stats["bits"], bits)
        digest.update(serialize({(q, u, k): row for k, row in enumerate(roots, 1)}))
        row, d, value, separate[key] = product_row(q, u, roots)
        products[key], fixed[key], cuts[key] = row, (*row[:2], value), (u, d)
    assert digest.hexdigest() == "63ff21ae4af2016f66c4673948e7cd0d8f1f02fc13e117410e13ab1ba8741dbf"
    assert (total["states"], total["terms"], bits) == (460999, 4427765, 142)
    print("sum of distinct state counts", total["states"], "terms", total["terms"], "max bits", bits)
    print("SHA256, integer roots", digest.hexdigest())
    report(products, fixed, separate, cuts, details)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="also print the 84 unweighted rational rows")
    run(parser.parse_args().rows)
