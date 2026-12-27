"""Exact constants, address checks and finite models for IssuedLeaves. Python 3.11+."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeJointLoss as joint
import Uniform2754WorkerThreeSelection as tree
import Uniform2754WorkerThreeUpperCuts as cuts

PIN = "5044e0a074d3d18736c66ed6bc78eb693dec6baa"
F = 131 * 2**121 - 33


def lean(name):
    return subprocess.check_output(
        ["git", "-C", HERE, "show", f"{PIN}:src/{name}.lean"], text=True
    )


def rates():
    source = lean("Uniform2752FinalPExtMeterRates")
    assert "r.fee + r.hit ≤ r.k * floorQ + (1 - decayC ^ r.k)" in source
    assert "1 / (131 * 2^121 - 33 : ℚ)" in source
    assert "abbrev K_HIT_144 : Nat := 128070" in lean("Alias29JointWord")
    assert "def ceiling : ℚ := m / (1 - 24*m)" in lean("Uniform2754TransportBottomDriverProbe")
    assert "def P_F : Nat := 131 * 2 ^ 121 - 33" in lean("Alias29TreeMul")
    assert "def ptNat (x : Point) := 22 * x.1.val + x.2.val + 1" in lean("AltField")
    assert "![1024*512*412,512*412,412,1]" in lean("Uniform2754ImagesLayout")
    assert "unpackCoefficients layouts_nonempty next" in lean("Uniform2752MachineTransfer")

    w = 2**128
    f = Q(1, w)
    c = Q(2**59 + 131, 131 * 2**179)
    m, v = (Q(-(-2**64 // d), 2**185) for d in (131, 135))
    rc, rv = (Q(1, d * 2**121) + Q(1, 2**185) for d in (131, 135))
    pk = (1 + Q(1, 2*w)) / (w // 5)
    gamma = m / (1 - 24*m)
    raised = (1 + Q(1, 2**60)) * gamma
    assert m <= rc and v <= rv and gamma < raised
    assert (1 + joint.C0*f) * gamma <= raised
    assert pk - 5*f - 6*f*f == Q(3*w+12, 2*w*w*(w-1))

    values = {
        "0": 0, "floorQ": f, "rateP0": Q(1, F), "rateC": rc, "rateV": rv,
        "rateM": 2*rc, "rateOffer2752": Q(128070, 2**144), "ratePk3": pk,
        "Uniform2754.Menu.m": m, "Uniform2754.Menu.Transport.Probe.ceiling": gamma,
    }

    def get(expr):
        if "*" in expr:
            n, term = expr.split("*")
            return int(n) * get(term.strip())
        return values[expr]

    # Reconstruct each numbered row from the pinned source.
    rows = {}
    for line in source.split("def actionTable2752 :", 1)[1].split("theorem ", 1)[0].splitlines():
        if "=>" in line:
            left, right = line.split("=>")
            k, fee, hit = right.strip()[1:-1].split(", ")
            rows[int(left.split()[1])] = int(k), get(fee), get(hit)
    assert rows == dict(enumerate((
        (1, 0, 0), (1, gamma, m), (1, m, m), (1, 0, 2*m), (1, 0, 2*rc),
        (1, 0, Q(128070, 2**144)), (1, f, 0), (1, f, rv), (1, rv, rc),
        (1, rc, rc), (1, Q(1, F), rc), (0, 0, 0), (2, 0, 4*rc), (3, 0, pk),
    )))
    for k, fee, h in [*rows.values(), (1, raised, m)]:
        assert 0 <= fee <= k*f and 0 <= h <= 1
        assert fee + h <= k*f + 1 - (1 - (c-f))**k
    assert 4*m + 3*(5*f + 6*f*f) < 20*f
    assert joint.PI >= 6*f*f
    # The worst linked-path cost increases in N. The reserve decreases in eps.
    assert joint.MAX_Q*f == Q(1, 2) and 4 <= joint.MAX_T
    assert 6*(joint.MAX_Q-4)*f*f < 3*f < joint.budget(4, joint.EPS)
    assert 12*f*f < f/16 < joint.budget(1, joint.EPS)
    assert joint.budget(3, 0) < 6*(joint.MAX_Q-3)*f*f
    print("rates", len(rows), "plus raised middle", "zero gap t=1 (q<4) or t=4")


def sites():
    # Compare each upward verifier turn with the selected heap entry.
    sizes = (512, 992, 512, 412)
    assert tuple(tree.SIZE[:4]) == sizes
    visits = 0
    headers = set()
    for layer, n in enumerate(sizes):
        h = (2*n - 1).bit_length() - 1
        cut = 2*n - (1 << h)
        assert cut == tree.CUT[layer]
        reached = set()
        for leaf in range(n):
            short = int(leaf >= cut)
            i = leaf - short*(cut//2)
            node = (1 << (h-short)) + i
            assert tree.index(layer, node) == leaf
            base = (layer << 12) | 256 | (leaf << 16)
            assert tree.header(layer, node) == base
            assert tree.shape(layer, node)[1] == (8, 3, 8, 5)[layer]
            reached.add(node)
            for turn in range(h-short-1):
                node //= 2
                reached.add(node)
                index = i >> (turn+1)
                header = 512 | (layer << 12) | (index << 16) | ((short+turn) << 28)
                assert tree.header(layer, node) == header
                assert (header >> 28) < h-1 and header != 0x80003200
                visits += 1
            assert node in (2, 3)
            if layer == 3:
                assert node == 2 + (leaf >= 256)
        assert reached == set(range(2, 2*n))
        for node in reached:
            header = tree.header(layer, node)
            assert header not in headers
            headers.add(header)
        for start in range(0, n, 12):
            g = min(12, n-start)
            assert F**(2*g+1) * 2**127 <= 2**(256*(g+1))
            points = [22*r+c+1 for r in range(g) for c in range(cuts.ROWS[layer][0]+9)]
            assert 2*g+1 <= len(set(points)) == len(points) and max(points) < F
    print("leaves", sum(sizes), "heap headers", len(headers), "parent turns", visits)


def last_slot():
    # A visit to the last slot must use a final step in one of the
    # last three columns. Check partial suffixes, including empty ones.
    witnesses = 0
    pairs = 0
    for layer, (plain, w, short, _) in enumerate(cuts.ROWS):
        m = (plain + 1)//2
        for offset, d in product(range(9), range(w)):
            starts = [w-2-j for j in range(d) if cuts.schedule(m, offset, j) == m+2]
            assert starts == ([w-2] if offset >= 6 and d else [])
            witnesses += len(starts)
        for column in range(plain+9):
            top = w-1-int(column < short)
            for issued, submitted in product(range(top+1), repeat=2):
                b = top-issued
                a = top-submitted
                # Last to first, until the first input below the issue.
                for step in range(top-1, a-1, -1):
                    if step < b:
                        assert step == b-1 and submitted > issued
                        break
                else:
                    assert submitted <= issued
                pairs += 1
        assert cuts.check_selector(cuts.pointers(), layer) > 0
    print("last-slot witnesses", witnesses, "ordered digit pairs", pairs)


def openings():
    # Two leaves, up to two opens each, over a small field. Which leaf
    # opens first is fixed per trial. Values from it choose the next
    # opening and a point for the observer. The guess is never fed back.
    field = range(7)
    samples = list(product(field, repeat=5))
    fibres = defaultdict(Counter)
    for coeff in samples:
        values = [sum(a*x**i for i, a in enumerate(coeff)) % 7 for x in field]
        for first in (0, 3):
            other = 3-first
            opened = []
            groups = [(first,), (first+1+values[first] % 2,)]
            groups += [(other,), (other+1+values[other] % 2,)]
            for size in range(5):
                if size:
                    opened.extend((x, values[x]) for x in groups[size-1])
                remaining = sorted(set(field) - {x for x, _ in opened})
                candidate = sum((x+1)*v for x, v in opened) % len(remaining)
                point = remaining[candidate]
                fibres[first, tuple(opened)][values[point]] += 1
    assert len(fibres) == 2*sum(7**k for k in range(5))
    for (_, opened), counts in fibres.items():
        assert counts == Counter({a: 7**(4-len(opened)) for a in field})
    print("polynomials", len(samples), "adaptive opening fibres", len(fibres))


def cache():
    # A single step, two live values and two possibilities for its pair.
    # An opening at the same leaf always has the same cut. Model the
    # entire four-action history, including reads before and after it.
    commands = (None, *product(range(2), repeat=3))
    total = clean = reused = 0
    for live, pair, target, step, cut in product(range(2), range(2), range(2), range(2), range(3)):
        for path in product(commands, repeat=4):
            replies = {}
            granted = False
            hit = mark = False
            for event in path:
                if event is None:
                    granted = True
                    continue
                x, y, z = event
                key = x, y
                known = granted and step >= cut
                genuine = key == (live, pair)
                if key not in replies:
                    hit |= not known and x == live
                    mark |= not genuine and z == target
                    replies[key] = (target if known and genuine else z, known)
                answer, first_known = replies[key]
                if known and not first_known and genuine:
                    assert hit
                    reused += 1
                if answer == target and not (hit or mark):
                    assert genuine and first_known and granted and step >= cut
                    clean += 1
            total += 1
    assert clean and reused
    print("cache histories", total, "clean matches", clean, "delayed reuses", reused)


def terminal():
    trace = lean("Uniform2754TransportBottomDriverTrace")
    framed = trace.split("def tickAsk ", 1)[1].split("| none =>", 1)[0]
    assert "(cached q es).getD" in framed and "(askHash d r T z m b)" in framed
    sign = trace.split("def tickSign ", 1)[1].split("def tick ", 1)[0]
    assert "| L+1 =>" in sign and "(askSign d r T m b)" in sign
    assert "def numberOf (a : BitVec 256) : Answer := a.toFin" in lean("Alias29ColumnClassify")
    assert "sd := g :: c.sd" in lean("Alias29ColumnTabs")

    # Check the two list descriptions on processed histories. A read
    # carries a full answer. Distinct signed messages can share one.
    frames = tuple(product(range(2), repeat=2))
    starts = (0, 1)
    events = (*frames, 0, 1, None)
    cases = repeated = equal = 0
    for answers in product(range(2), repeat=4):
        words = dict(zip(frames, answers))
        for prior in product(events, repeat=3):
            for last in frames:
                path = (*prior, last)
                padded = [None]
                log = {}
                for event in path:
                    if isinstance(event, int):
                        padded.extend((None, None))
                        log[event] = words[starts[event], event]
                    padded.append(event)
                signed = set()
                observed = {}
                sd = []
                reads = 0
                for event in padded:
                    if isinstance(event, int):
                        if event not in signed:
                            signed.add(event)
                            sd.insert(0, words[starts[event], event])
                    elif event is not None:
                        reads += 1
                        observed.setdefault(event, words[event])
                assert reads == sum(isinstance(x, tuple) for x in path)
                assert sd == list(reversed(log.values()))
                assert observed[last] == words[last] and last in observed
                equal += len(sd) == 2 and sd[0] == sd[1]
                repeated += last in prior
                cases += 1
    assert equal and repeated
    print("terminal annotations", cases, "cached final frames", repeated, "equal signed digests", equal)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so assertions are enabled")
    rates()
    sites()
    last_slot()
    openings()
    cache()
    terminal()
    joint.product_key()
