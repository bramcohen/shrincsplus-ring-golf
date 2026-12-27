"""Finite checks for UpperLaw, with exact masses. Run with Python 3.11+."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "89fd87e75a483895bf2e04786e8222ccca884d28"


def source(name, rev=PIN):
    return subprocess.check_output(
        ["git", "-C", HERE, "show", f"{rev}:src/{name}.lean"], text=True
    )


def parameters():
    layout = source("Uniform2754ImagesLayout")
    assert "![1024*512*412,512*412,412,1]" in layout
    assert "![43,83,43,35]" in layout and "![8,8,8,4]" in layout
    coef = source("Alias29TreeCoef")
    assert "min 12 (htN l - 12 * g)" in coef
    assert "2 * grpLeaves l g + 1" in coef
    assert "22 * x.1.val + x.2.val + 1" in source("AltField")
    assert "def P_F : Nat := 131 * 2 ^ 121 - 33" in source("Alias29TreeMul")
    header = source("Uniform2752PacketClassifier")
    assert ".wotsChain layer w1 (w0 / 65536 % 4096)" in header
    assert "(w0 / 2^28 % 32) (w0 / 2^33 % 128)" in header
    assert "else if tag = 4 then .offer (layer % 4)" in header
    assert "0x80003a00+2^33*j" in source("Alias29PkQueries")
    assert "∀ d ∈ F a, y d = x d" in source("Uniform2752FailureMask")
    rows = source("Uniform2752MaskRows")
    assert "exhausted (unitPolicy ℓ carry).step (data ℓ).offers 14 ()" in rows
    assert "Laws (avgKeys nu (original D)) (productFail L W)" in rows

    groups = coefficients = interiors = finals = 0
    field = 131 * 2**121 - 33
    for layer, trees, leaves, cols, width in (
        (0, 1024 * 512 * 412, 512, 21, 53),
        (1, 512 * 412, 992, 22, 42),
        (2, 412, 512, 21, 53),
        (3, 1, 412, 22, 42),
    ):
        sizes = [min(12, leaves - i) for i in range(0, leaves, 12)]
        assert len(sizes) == (43, 83, 43, 35)[layer]
        assert sizes[-1] == (8, 8, 8, 4)[layer]
        groups += len(sizes) * trees
        for g in sizes:
            n = 2*g + 1
            points = {22*r+c+1 for r in range(g) for c in range(cols)}
            assert n <= len(points) == g * cols and max(points) < field
            assert field**n << 127 <= 1 << (256*(g+1)) < field**n << 128
            coefficients += trees * n
        for c in range(cols):
            last = width - int(layer == 3 and c == 0)
            interiors += trees * leaves * (last-1)
            finals += trees * leaves
            for s, leaf, mask in product(range(last), (0, leaves-1), range(8)):
                w = layer << 12 | leaf << 16 | c << 28 | s << 33 | mask << 40
                assert w & 4095 == 0 and w not in (0x80003200, 0x80003A00, 0x280003A00)
                assert (w >> 12 & 15, w >> 16 & 4095) == (layer, leaf)
                assert (w >> 28 & 31, w >> 33 & 127, w >> 40) == (c, s, mask)
        for leaf in range(leaves):
            judge = 4 + 256*layer + (leaf << 12)
            assert (judge >> 8 & 15, judge >> 12) == (layer, leaf)
    ring = source("Uniform2754CallsAddress")
    assert "(r.degree.val+1) * 2^8 + r.site.val * 2^14 + r.row.val * 2^26" in ring
    assert "1 ≤ deg1 ∧ deg1 ≤ 7 ∧ row < 2 then .ringUnary" in header
    unary = 0
    for degree, site, row, nonce in product(range(8), range(256), range(2), range(5)):
        serial = (degree+1) << 8 | site << 14 | row << 26 | nonce << 32
        assert (serial >> 26 & 63) == row
        assert 1 <= (serial >> 8 & 63) <= 8
        unary += (serial >> 8 & 63) < 8
    assert unary == 7 * 256 * 2 * 5
    print("unary serials in the owner block", unary)
    count = [(2**64+130-v) // 131 for v in range(131)]
    assert sum(count) == 2**64 and max(count) - min(count) == 1
    assert sum(count) * 2**121 == 2**185
    assert 131 * max(count) <= 2**64 + 131
    print("groups", groups, "field coefficients", coefficients)
    print("interior words", interiors, "final words", finals)
    print("third-limb fibre sizes", sorted(Counter(count).items()))


def vectors(n, m=2):
    return product(range(m), repeat=n)


def chains():
    # A two-step plain column and one folded step in a second column.
    # Three raw symbols project to two labels. The final four cells encode
    # both the live start and the other endpoint.
    masses = defaultdict(Counter)
    tables = 0
    for raw in range(5):
        a = raw % 2
        weight = (2, 3)[a]  # 6 divided by the raw fibre size
        seen = set()
        for z, tail, folded, *free in vectors(8, 3):
            positions = (a, 2 + z % 2, 4 + 2*(1-a) + tail % 2)
            cells = dict(zip(positions, (z, tail, folded), strict=True))
            cells.update(zip(sorted(set(range(8)) - cells.keys()), free, strict=True))
            table = tuple(cells[i] for i in range(8))
            u = table[a]
            v = table[2 + u % 2]
            w = table[4 + 2*(1-a) + v % 2]
            assert (u, v, w) == (z, tail, folded)
            seen.add(table)
            masses[v, w][a, u] += weight
        assert len(seen) == 3**8
        tables += len(seen)
    assert len(masses) == 9
    for hist in masses.values():
        assert hist == Counter({(a, z): 6 * 3**5 for a in range(2) for z in range(3)})
    print("raw-table inverses", tables, "exposed endpoint fibres", len(masses))
    return masses


BLOCKS = tuple(vectors(3))


@cache
def classify(e, v):
    """Two partial maps with a duplicate witness. None disables a block."""
    if e is None:
        return v, None, False
    witnesses = [(0, e, None), (1, None, 1-e), (0, e, None)]
    matches = {
        r for r in witnesses if all(x is None or x == y for x, y in zip(r, v))
    }
    assert len(matches) <= 1

    # A full-block zero witness can depend on the spare bit outside success.
    zero = v[1 + v[0]] != (e ^ v[0]) and v[2 - v[0]] == 1
    if matches:
        assert not zero
        return matches.pop(), e ^ v[0], False
    return v, None, zero


@cache
def owner(carry, v):
    # A success may be inactive. Only an active record frees its last bit.
    t = 0 if carry is None else carry
    status = v[0] == t
    active = status and v[1] == 0
    return (v[:2] + (None,) if active else v), status, active


def partition(masses):
    singles = 0
    for e in (None, 0, 1):
        atoms = Counter(classify(e, v) for v in BLOCKS)
        for (r, digit, failed), n in atoms.items():
            assert n == 2**r.count(None)
            if digit is None:
                assert n == 1
                singles += 1
            if failed:
                assert digit is None
        if e is not None:
            # Missing records with a zero and without a zero both occur.
            assert {z for _, d, z in atoms if d is None} == {False, True}
        else:
            assert len(atoms) == len(BLOCKS)

    checked = inactive = 0
    fibre_count = 0
    for e in range(2):
        fibres = Counter()
        fixed = {}
        for top, left, right, u, v in product(BLOCKS, repeat=5):
            rt, dt, ft = classify(e, top)
            records = [rt]
            facts = []
            for side, block, own in ((0, left, u), (1, right, v)):
                incoming = None if dt is None else dt ^ side
                r, digit, failed = classify(incoming, block)
                ro, ok, active = owner(digit, own)
                records.extend((r, ro))
                leaf = not (ft or failed or ok)
                available = active and digit is not None
                inactive += int(ok and not active)
                facts.append((digit, failed, ok, active, leaf, available))

                # Collapse the outer existential by grouping all tables with
                # the same F. At a leaf this even omits the other higher sibling.
                key = (top, side, block)
                assert fixed.setdefault(key, failed) == failed
                assert fixed.setdefault((key, own), leaf) == leaf
                if failed:
                    assert incoming is not None
                    assert block[1+block[0]] != incoming ^ block[0]
                if leaf:
                    assert own[0] != (0 if digit is None else digit)
            fibres[tuple(records), dt, ft, tuple(facts)] += 1
            checked += 1

        # Since every free coordinate is binary, equality proves that each
        # product atom contains every completion, with no change of mask.
        for (records, dt, ft, facts), n in fibres.items():
            assert n == 2**sum(r.count(None) for r in records)
            assert all(not a or d is not None for d, _, _, _, _, a in facts)
        fibre_count += len(fibres)
        for (v, w), hist in masses.items():
            if v % 2 == e:
                # The two group choices and three hidden words have equal
                # mass at each exposed atom, including the exact final words.
                for n in set(fibres.values()):
                    assert sorted(n*k for k in hist.values()) == [n*6*3**5]*6
    assert checked == 65536 and fibre_count == 32144
    assert inactive == 32768 and singles == 16
    print("full tables", checked, "joint atoms", fibre_count, "inactive successes", inactive)


def witness_parameters():
    rev = "d40d4c176c5c07b2b31e26efaf61ece393c92065"
    assert "abbrev Seed := SecretKey × (D → Ans)" in source("Alias29ColumnReseed", rev)
    assert "mask L (W x.1) x.2" in source("Uniform2752MaskAverage", rev)
    upper = source("Uniform2752MaskUpperWitness", rev)
    owner_src = source("Uniform2752MaskOwnerWitness", rev)
    assert "fixed := {q | q.1 ∈ C.G}" in owner_src
    assert "classes2752.layoutWith D deepAt deep_classes_none" in owner_src
    assert "theorem layoutWith_fixed_G" in owner_src
    for row in ("top", "suffix", "branch"):
        assert "theorem mem_field_" + row in upper
    assert "theorem mem_leafField" in owner_src
    assert "(¬ Ub.W p.2 x ∧ ¬ Us.W p.2.2 x ∧ ¬ Ut.W p.2.2.2 x) ∧ Uo.W p x" in owner_src
    assert "def usable (x : Failures)" in source("MomentKeyMass", rev)


def read_record(endpoint, records, status):
    """Compute three upper fields and the cleared owner field from the record."""
    e = endpoint
    bits = []
    for r in records:
        if None in r:
            assert e is not None and r[1+r[0]] == e ^ r[0]
            bits.append(False)
            e ^= r[0]
        else:
            bits.append(e is not None and r[1+r[0]] != e ^ r[0] and r[2-r[0]] == 1)
            e = None
    return tuple(bits) + (not any(bits) and not status,)


def record_fibres():
    """Vary both placement arguments and the fixed, upper and normalized cells."""
    counts = defaultdict(Counter)
    fixed_words = defaultdict(set)
    outputs = {}
    incomplete = defaultdict(set)
    bad_raw = bad_key = False
    checked = 0
    for rho, sk in vectors(2):
        for fixed in vectors(4):
            # Two placement bits select a final answer inside the fixed set.
            endpoint = fixed[2*sk + rho]
            for top, suffix, branch, own in product(BLOCKS, repeat=4):
                e = endpoint
                records, flags = [], []
                for block in (top, suffix, branch):
                    r, e, zero = classify(e, block)
                    records.append(r)
                    flags.append(zero)
                _, ok, _ = owner(e, own)
                rec = (endpoint, tuple(records), ok)
                flags = tuple(flags) + (not any(flags) and not ok,)
                assert read_record(*rec) == flags
                assert outputs.setdefault(rec, flags) == flags
                counts[rec][rho, sk] += 1
                fixed_words[rec].add(fixed)
                incomplete[rec[:-1]].add(flags)
                checked += 1

    # A toy usable predicate rejects any failure. A row testing a placement
    # bit directly can change this predicate within the very same record.
    for rec, hist in counts.items():
        assert len(hist) == 4 and len(set(hist.values())) == 1
        assert len(fixed_words[rec]) > 1
        flags = outputs[rec]
        if not any(flags):
            bad_raw |= len({not (any(flags) or rho) for rho, sk in hist if sk == 0}) == 2
            bad_key |= len({not (any(flags) or sk) for rho, sk in hist if rho == 0}) == 2
    assert bad_raw and bad_key
    assert any(len(s) > 1 for s in incomplete.values())
    assert checked == 262144
    print("placed tables", checked, "record fibres", len(counts), "negative controls", 3)


def next_read(positions, prefix, usable):
    """One ignored prefix step, adaptive order, a repeat and an optional stop."""
    s = len(prefix)
    if not usable or s == 0:
        return None
    if s == 1:
        return positions[0]
    if s == 2:
        return positions[1 + prefix[1]]
    if s == 3:
        return positions[0]  # served from the public cache
    return None if prefix[2] else positions[2 - prefix[1]]


def move(positions, words, tape, usable):
    w, d = words.copy(), list(tape)
    seen = set()
    for s, value in enumerate(tape):
        j = next_read(positions, tape[:s], usable)
        if j is not None and j not in seen:
            w[j], d[s] = value, words[j]
            seen.add(j)
    return w, tuple(d)


def invert(positions, words, tape, usable):
    w, d = words.copy(), []
    seen = set()
    for value in tape:
        j = next_read(positions, d, usable)
        if j is None or j in seen:
            d.append(value)
        else:
            d.append(words[j])
            w[j] = value
            seen.add(j)
    return w, tuple(d)


def permutations():
    # Physical addresses for the free chain, successful block and owner.
    checked = 0
    for a, e, base, usable in vectors(4):
        positions = (1-a, 2+e, 4+base)
        outputs = set()
        for w, tape in product(vectors(3), vectors(5)):
            words = dict(zip(positions, w, strict=True))
            after, rest = move(positions, words, tape, usable)
            assert invert(positions, after, rest, usable) == (words, tape)
            if usable:
                assert after[1-a] == tape[1]
                assert after[positions[1 + tape[1]]] == tape[2]
                last = positions[2 - tape[1]]
                assert after[last] == (words[last] if tape[2] else tape[4])
            else:
                assert (after, rest) == (words, tape)
            assert (rest[0], rest[3]) == (tape[0], tape[3])
            outputs.add((tuple(after.values()), rest))
            checked += 1
        assert len(outputs) == 2**8
    print("free-word permutations", checked, "pointwise inverses")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    parameters()
    partition(chains())
    witness_parameters()
    record_fibres()
    permutations()
