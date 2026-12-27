"""Arithmetic of the common repair term. Python 3.11+, pinned Git history.

With --logs also check disjoint terminal and interior rows, direct openings
and projected prices. The optional logs are outputs of the paper replays.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import product
from math import ceil
from pathlib import Path
import re
import subprocess
import sys


if not __debug__:
    raise SystemExit("Run without -O so the checks are active.")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeFourReceipt import FIX, direct_prices
from Uniform2754WorkerThreeWalkSum import check_logs as check_walks


PIN = "c0f310491e0ac341dd9add0edce702d5c996e66b"
MID = "fdc99f47ca9718e98513ea275d9c1398b76ca52f"
LOCAL = "d2d52014889e49143e53996e69412118947a7edf"
DATES = "1a72f82bd73ed78793bd58ca454b82a85abbea00"
T = 2**20
B = 10**9
U = 10**6
WIDTHS = (16, 32, 64)
RIM = "Uniform2754ChainRim"
SHIFT = "Uniform2754ChainRadiusProofJointShift"
WARM = "Uniform2754ChainWarmProof"
LATE = "Uniform2754ChainLateProof"
PREFIX = "Uniform2754WorkerThree"


@cache
def show(name, rev=PIN):
    path = name if name.endswith(".md") else "src/" + name + ".lean"
    return subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=ROOT, text=True)


def expect(name, *pieces):
    body = " ".join(show(name).split())
    for piece in pieces:
        assert piece in body, (name, piece)


def note(stem):
    return show("docs/reduction/" + PREFIX + stem + ".md")


def git(*args):
    return subprocess.check_output(["git", *args], text=True, cwd=ROOT).splitlines()


def modules(pin):
    files = git("ls-tree", "-r", pin, "--", "src")
    return {f[4:-5].replace("/", "."): h.split()[2]
            for line in files for h, f in [line.split("\t", 1)] if f.endswith(".lean")}


def imports(roots, src):
    """Discover the local imports at the integration revision."""
    deps = {}
    pending = list(roots)
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        while pending:
            m = pending.pop()
            if m in deps or m not in src:
                continue
            proc.stdin.write((src[m] + "\n").encode())
            proc.stdin.flush()
            key, kind, size = proc.stdout.readline().split()
            assert key.decode() == src[m] and kind == b"blob", m
            text = proc.stdout.read(int(size)).decode()
            assert proc.stdout.read(1) == b"\n"
            here = set()
            for line in text.splitlines():
                line = line.partition("--")[0].strip()
                if re.match(r"(?:(?:public|private|meta)\s+)*import\b", line):
                    match = re.fullmatch(r"import\s+([\w.']+)", line)
                    assert match, (m, line)
                    here.add(match[1])
            deps[m] = here
            pending.extend(here)
        proc.stdin.close()
        assert proc.wait() == 0
    return deps


def reach(deps, roots):
    pending, seen = list(roots), set()
    while pending:
        m = pending.pop()
        if m not in seen:
            seen.add(m)
            pending.extend(deps.get(m, ()))
    return seen


def revisions():
    src = modules(PIN)
    groups = {
        LOCAL: [WARM + "Rows", SHIFT + "LightJoined", RIM + "WarmSweep",
                "Uniform2754OrdinaryHistoryProbePickFundedLedger"],
        DATES: ["Uniform2754ChainPhysicalInvoiceSplit", LATE + "DpPooled",
                LATE + "DpSharedTotal", LATE + "SatDirect"],
    }
    graph = imports([r for roots in groups.values() for r in roots], src)
    for pin, roots in groups.items():
        assert set(roots) <= src.keys()
        changed = git("diff", "--no-renames", "--name-only", pin, PIN, "--", "src")
        changed = {p[4:-5].replace("/", ".") for p in changed if p.endswith(".lean")}
        names = reach(graph, roots)
        assert not names & changed, sorted(names & changed)[:10]
        print(pin[:8], "unchanged local modules", len(names & src.keys()),
              "imports outside the local tree", len(names - src.keys()))

    # The price is read from the plan, not from its physical comparison proof.
    old = modules(FIX)
    same = [WARM, WARM + "Rows", WARM + "Invoice", WARM + "Q3", WARM + "TraceReady",
            "Alias29ContactsInitial", "Alias29ExternalEvent", "Alias29Normalize", "Alias29HeavySum",
            "Uniform2754OrdinaryHistoryProbePickBandsWell", "Uniform2754OrdinaryHistoryDrawFee"]
    same += [RIM + x for x in (
        "Sweep", "WarmLibrary", "WarmShared", "WarmMasks", "WarmSweep", "WarmCore",
        "WarmBridge", "WarmIdle", "Action", "Book", "Books", "Feature", "Stack",
        "WarmQuote", "WarmLift", "WarmLabels", "WarmKernel", "WarmCompact", "Rough",
        "Broad", "Bridge", "OffsetAction", "OffsetTerminal", "Fallback", "Fees",
        "Starts", "Shared", "Duplex", "LateRows", "Signed")]
    assert len(set(same)) == 41 and all(src[m] == old[m] for m in same)
    hist = {m for m in src.keys() | old.keys() if m.startswith(RIM + "Hist")}
    assert hist and all(src[m] == old[m] for m in hist)
    owners = RIM + "Owners"
    assert src[owners] != old[owners]
    for rev in (PIN, FIX):
        early, = re.findall(r"^def earlyUnit .*?(?=\n\n)", show(owners, rev), re.M | re.S)
        assert " ".join(early.split()) == (
            "def earlyUnit (t : Wide.Ticket) (flag : Bool) := "
            "Repeated.fee (28+t.d.val) t.j (options 8 t.j t.n) 1 flag")
    expect(RIM + "Sweep", "if i=0 then 0 else W.read 7", "(W i (j.val+1) d).initial")
    expect(WARM, "def canonical : RowPlan := ⟨keep, fine u k q d A D W keep, "
           "loose k q d A D W, majorant A⟩")
    expect(WARM + "Invoice", "canonical (Event.width i) 26 n d (lanes shelf unit (Event.width i)) "
           "(finalLane HistU16B8N1.catalogue unit) sharedRaw.expand (keep i n d)")
    expect(RIM + "Roles", "else pairRate (v j) u a l flag")
    expect(RIM + "WarmLibrary", "theorem jointValid (now : Current)")
    missing = {m for m in reach(graph, [WARM + "Rows"]) - src.keys() if m.startswith((RIM, WARM))}
    absent = sorted(m for m in missing if m.startswith(RIM + "Hist"))
    assert len(absent) == 38 and missing - set(absent) == {RIM + "Guide"}
    print("available histogram sources compared", len(hist), "changed Owners, same earlyUnit")
    print("outside local pricing sources", RIM + "Guide", "and", len(absent), "histogram imports")
    print("absent catalogue modules after", RIM + "Hist", *(m[len(RIM + "Hist"):] for m in absent))
    for q in range(8, 20):
        expect(WARM + f"TraceFrameQ{q}", "theorem payable (fee : Row → ℚ)",
               f"Frames.rates {q-1} (.inl s) ≤ fee (.inl s)",
               f"Frames.rates {q-1} (.inr k) ≤ fee (.inr k)",
               f"(Frames.table book fee).amount {q-1} (2^192) ≤ x",
               f"Tight.Witness (2^500) {q-1} x")
    expect(WARM + "TraceLagHornerMenuQ8Total", "theorem loadEightVia (g : checkedGroups) (r : Good)",
           "∀ d : Fin 4,checkedBills d", "upper : ∀ d,complete8 d ≤ values d", "endPrice :")
    rate = "Uniform2754OrdinaryHistoryDrawPrecise"
    assert "none,none => Warm.basicWeight v 1" in show(rate, FIX)
    expect(rate, "none,none => basicWeight v 1")
    changed = set(git("diff", "--diff-filter=MD", "--name-only", MID, PIN,
                      "--", "src/Uniform2754ChainRadiusProofJoint*.lean"))
    names = [SHIFT + f"LightSweep10U{u}" for u in WIDTHS]
    assert changed == {f"src/{name}.lean" for name in names}
    for name in names:
        a, b = (show(name, p).splitlines() for p in (PIN, MID))
        assert a[0].startswith("import ") and b[0].startswith("import ") and a[1:] == b[1:]
    print("unchanged warm files", len(same), "terminal changes in existing files", len(changed),
          "import lines only")


def split():
    expect("Alias29ContactsBill", "∑ k, ∑ i, Load.commonPrice k i * r k i",
           "def repairRate : Rates := fun k i => avg (fun a : Bucket (i.val+1) => additional k a)",
           "tableCost (fun k i => x k i + y k i) = tableCost x + tableCost y")
    expect("Alias29Balance", "tableCost repairRate = smallBill pairedRate + smallBill deepRate",
           "∑ j : Fin 44, occurrenceCost (deepAt j.val) k n")
    expect("Uniform2752FinalPProductAssemblyStoreC",
           "else repairRate k i + Load.unitCap k * (D k i h).meanRoot",
           "else repairRate k i + Load.unitCap k * (D k i h).feeRoot",
           "else Load.unitCap k * (D k i h).diagRoot")
    expect("Uniform2754FinalOccurrence21", "if i.val+1 ≤ 2 then 0",
           "∑ d : Fin 4, occurrenceCost (deepAt (28+d.val)) k (i.val+1)",
           "smallBill deepRate = tableCost actualFour + tableCost otherLayers")
    expect("Uniform2754OrdinaryHistorySplitThree", "1 ≤ j.val ∧ j.val ≤ 27")
    expect(RIM + "PostLagLoad", "if inRange j ∧ 4 ≤ i.val+1 then X j k i else 0")
    expect("Uniform2754OutsideTripleEdgePrice", "if 32 ≤ j.val then smallBill",
           "outsideEdge ≤ 9199/10^9 + late")
    expect("Uniform2754ChainPhysicalInvoiceSplit", "theorem exactValid : Valid exactRows",
           "totalCost exactRows = totalCost tripleRows + totalCost otherRows + totalCost gapRows")
    expect("Uniform2754ChainPhysicalInvoiceBudget", "R + C + L + 9199/1000 ≤ lo",
           "smallBill deepRate ≤ lo / 10^6")
    expect("Uniform2752LocalFourCost", "min (netComputed choose k n d m g r b) (netComputed1")
    expect("Uniform2752LocalFourLedger", "tableCost (posted (localFour choose) 26) ≤ x/10^6",
           "tableCost actualFour ≤ (x+123/1000)/10^6")
    expect(LATE + "DpPooled", "Edge.late * 10^6 * 2^20 = pooled direct + pooled projected + pooled incomplete")
    expect("Uniform2754PairedLowComplete", "charge (smallBill pairedRate) ≤ 2786815191/10^6")
    expect("Uniform2752M1", "5713/4379 * (2786815191/10^6) + 5713/4002 * l")

    counts = Counter()
    for _, n, j in product(WIDTHS, range(1, 29), range(44)):
        flags = {"tiny": n <= 2 or (n == 3 and 1 <= j <= 27),
                 "first": n >= 3 and j == 0,
                 "interior": n >= 4 and 1 <= j <= 27,
                 "four": n >= 3 and 28 <= j <= 31,
                 "late": n >= 3 and j >= 32}
        selected, = (name for name, value in flags.items() if value)
        counts[selected] += 1
    assert counts == {"tiny": 345, "first": 78, "interior": 2025, "four": 312, "late": 936}
    print("index partition", sum(counts.values()), dict(counts))


def terminal():
    prices = {}
    for stem, last in (("Walk", 9), ("Spill", 12), ("HighWalk", 19), ("LastWalk", 28)):
        table = note(stem).split("| q | Width 16 |", 1)[1].split("\n\n", 1)[0]
        for row in table.splitlines()[2:]:
            q, a, b, c, total, *_ = map(int, row.strip("|").replace(",", "").split("|"))
            assert q == len(prices)+3 and min(a, b, c) >= 0 and a+b+c == total
            prices[q] = a, b, c
        assert len(prices) == last-2
    body = show(SHIFT + "Forecast").split("def fiveReference ", 1)[1]
    ref = list(map(int, re.search(r"\[([\d,\s]+)\]", body)[1].split(",")))
    assert len(ref) == 28 and ref[:5] == [0, 0, 5, 763, 19844]
    paid = 0
    for i, stem in enumerate(("PriceThree", "FourOnce", "FiveTotal"), 2):
        inc, = re.findall(rf"theorem paidJoined\w+ : joined {i} ≤ fiveReference {i} \+ (\d+)/10\^9",
                          " ".join(show(SHIFT + "Light" + stem).split()))
        paid += ref[i]+int(inc)
    small, tail = (sum(sum(prices[q]) for q in rows) for rows in (range(3, 6), range(6, 29)))
    assert (small, paid, tail) == (16806, 1382519568, 103713886858)
    print("natural and paid at 3-5, then common tail", small, paid, tail)
    return prices, small+tail, paid+tail


def dates():
    inside = dict((int(u), int(t.replace(",", ""))) for u, t in
                  re.findall(r"^\| (16|32|64) \| 4–28 \| ([\d,]+) \|$", note("Interior"), re.M))
    assert set(inside) == set(WIDTHS)
    direct = {int(u): (int(x.replace(",", "")), int(y.replace(",", "")))
              for u, x, y in re.findall(r"^\| (16|32|64) \| ([\d,]+) \| ([\d,]+) \|", note("Late"), re.M)}
    assert set(direct) == set(WIDTHS)
    projected = {}
    for row in note("LateProjection").split("| Zero-based date |", 1)[1].split("\n\n", 1)[0].splitlines()[2:]:
        j, a, b, c = map(int, row.strip("|").replace(",", "").split("|"))
        assert j not in projected and min(a,b,c) >= 0
        projected[j] = a, b, c
    assert set(projected) == set(range(32, 40))
    assert sum(3*(29-(10 if j <= 34 else 9 if j == 35 else 11)) for j in projected) == 447
    incomplete, = re.findall(r"theorem weightedIncompleteClosed : pooled incomplete ≤ (\d+) :=",
                             show(LATE + "DpIncompleteClosed"))
    ticks = (sum(inside.values()), sum(map(sum, direct.values())),
             sum(map(sum, projected.values())), int(incomplete))
    assert ticks == (2132570680, 665816948, 89133172, 384789314)
    print("interior, direct, projected, incomplete in ticks", *ticks)
    return inside, direct, projected, ticks


def check_interior(paths, expected):
    from Uniform2754WorkerThreeInterior import W, weights
    rows, parts = {}, {}
    for path in paths:
        for line in path.read_text().splitlines():
            if line.startswith("Interior "):
                _, u, n, ticks, digest = line.split()
                key = int(u), int(n)
                assert key not in rows and re.fullmatch("[0-9a-f]{64}", digest)
                rows[key] = int(ticks), digest
            if line.startswith("Part "):
                u, n, branch, e, ticks = map(int, line.split()[1:])
                key = u, n, branch, e
                assert key not in parts and ticks >= 0
                parts[key] = ticks
    assert set(rows) == set(weights()) == set(product(WIDTHS, range(4, 29)))
    assert set(parts) == set(product(WIDTHS, range(4, 29), (0, 1), W.EXITS))
    h, margins = sha256(), Counter()
    for (u, n), (ticks, tag) in sorted(rows.items()):
        h.update(f"{u} {n} {ticks} {tag}\n".encode())
        gross = sum(parts[u, n, b, e] for b, e in product((0, 1), W.EXITS))
        gross += ceil(weights()[u,n]*W.spill(u,n))
        assert 0 <= gross-ticks <= 16
        margins[gross-ticks] += 1
    assert h.hexdigest() in note("Interior")
    assert {u: sum(rows[u,n][0] for n in range(4,29)) for u in WIDTHS} == expected
    assert sum(i*n for i,n in margins.items()) == 809
    print("interior rows, parts and display overcount", len(rows), len(parts), 809)


def check_direct(path, expected):
    from Uniform2754WorkerThreeLate import costs
    low, targets, units = costs()
    assert low == sum(pair[0] for pair in expected.values())
    text = path.read_text()
    h, fees = sha256(), {}
    for line in text.splitlines():
        if line.startswith("Opening "):
            n, u, v = map(int, line.split()[1:])
            assert (u,n) not in fees and 0 < 20*v <= 19*targets[u,n]
            h.update(f"{n} {u} {v}\n".encode())
            fees[u,n] = ceil(units[u,n]*v)
    assert h.hexdigest() in note("Late")
    assert set(fees) == set(targets) == set(product(WIDTHS, range(7,29)))
    assert {u: sum(fees[u,n] for n in range(7,29)) for u in WIDTHS} == {
        u: pair[1] for u, pair in expected.items()}
    for n in range(7,29):
        assert "Load " + " ".join(map(str, [n, *(fees[u,n] for u in WIDTHS)])) in text.splitlines()
    print("late direct openings", len(fees))


def check_projection(path, expected):
    groups, dates = {}, {}
    text = path.read_text()
    for line in text.splitlines():
        if line.startswith("Date "):
            j, a, b, c = map(int, line.split()[1:])
            assert j not in dates
            dates[j] = a, b, c
        if line.startswith("Plan "):
            j, k, lo, hi, *factors = map(int, line.split()[1:])
            assert k in range(3) and j in expected and 1 <= lo <= hi <= 28
            assert len(factors) == 3 and min(factors) >= 4096
            for n in range(lo, hi+1):
                assert (j,k,n) not in groups
                groups[j,k,n] = tuple(factors)
    assert dates == expected
    assert set(groups) == {(j,k,n) for j in expected for k in range(3)
                           for n in range(10 if j <= 34 else 9 if j == 35 else 11, 29)}
    for start in ("Plans 50 Steps 1762 Cells 36984", "Prices 447 Profiles 64992"):
        digest, = re.findall(rf"^{start} ([0-9a-f]{{64}})$", text, re.M)
        assert digest in note("LateProjection")
    print("projection prices", len(groups))


def check_details(paths):
    # Hash by keyed lines, so splits of the interior calculation give the same result.
    stages = []
    for path in paths[:2]:
        load = None
        for line in path.read_text().splitlines():
            if line.startswith("load "):
                load = line.split()[1]
            elif line.startswith("stages "):
                assert load is not None
                stages.append(load + " " + line)

    def verify(lines, expected):
        blob = "".join(line + "\n" for line in sorted(lines))
        assert sha256(blob.encode("ascii")).hexdigest() == expected, expected

    verify(stages, "f0d22fd091cf69b42c2010054ce3461af83863b1a4847847bd3944a989d0d1e9")
    for files, prefix, digest in (
        (paths[2:3], "Load ", "09e177d0a916842c3319f19d0bda50b93b67adce28966526a44a810428871ff9"),
        (paths[3:4], "Plan ", "b495175fc3cf2c20d945ae22207d2e911a1ab82ceb49bd4ebf1eae53bc83b6da"),
        (paths[4:], "Part ", "077806ac810cb2197302b30be23004af8f68253bfd50c54e17740e4794c22e02"),
    ):
        verify((s for file in files for s in file.read_text().splitlines() if s.startswith(prefix)), digest)


def ceiling(value):
    z = ceil(value * B)
    return f"{z//B}.{z%B:09}"


def repair(w, natural, paid, ticks):
    s, f = Q(5713, 4002), Q(5713, 4379)
    assert (s, f) == (Q(197,138), Q(197,151))
    pair = f * Q(2786815191, U)
    extra = Q(123+9199, 1000)
    den = 2048 * B
    assert den == 1953125*T
    inside, *late = ticks
    assert sum(late) == 1139739434
    assert Q(inside+809,T) <= 2034 and Q(sum(late),T) <= 1087
    assert w == 958914184783
    assert paid >= natural
    slots = {}
    for cap, expected in ((9712, 8698096117516211), (10375, 9649262168277633)):
        budget = ((cap-pair)/s - extra)*den
        assert expected <= budget < expected+1
        slots[cap] = expected
        total = (expected-1953125*sum(ticks))//2048
        print("repair cap, integer limit, available warm plus terminal in billionths", cap, expected, total)
        for t in (natural, paid):
            spent = 2048*(w+t) + 1953125*sum(ticks)
            deep = Q(w+t,B) + Q(sum(ticks),T) + extra
            mass = pair + s*deep
            assert spent <= expected
            assert deep == extra + Q(spent,den)
            assert mass <= cap
            if cap == 9712:
                target = "9620.964522153" if t == natural else "9622.938094936"
                assert ceiling(mass) == target
                print("terminal retained deep repair", ceiling(Q(t,B)), ceiling(Q(w+t,B)+Q(123,1000)),
                      ceiling(deep), ceiling(mass))
    loose = 1590 + 2034 + 1087 + extra
    assert loose == Q("4720.322") and pair + s*loose < Q("10374.210") < 10375
    assert 2048*1590*B + 1953125*(2034+1087)*T <= slots[10375]
    assert 630*B - 1382519568 == 628617480432
    # The looser late input can also use the published direct targets.
    old = 723609753 + 89609654 + late[-1]
    assert old <= 1144*T
    assert 2048*(w+paid) + 1953125*(inside+old) <= slots[9712]
    print("round ceilings, deep and repair", ceiling(loose), ceiling(pair+s*loose))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, nargs="+", help="Walk, HighWalk, Late, LateProjection, then Interior logs")
    paths = parser.parse_args().logs
    if paths and len(paths) < 5:
        parser.error("--logs requires at least five paths")
    revisions()
    split()
    prices, _ = direct_prices()
    terms, natural, paid = terminal()
    inside, direct, projected, ticks = dates()
    if paths:
        check_details(paths)
        check_walks(paths[:2], terms)
        check_direct(paths[2], direct)
        check_projection(paths[3], projected)
        check_interior(paths[4:], inside)
    repair(sum(prices), natural, paid, ticks)


if __name__ == "__main__":
    main()
