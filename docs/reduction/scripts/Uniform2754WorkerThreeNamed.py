"""Named tariffs, first-word fees and simultaneous visits at the cut 28."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import re


MOD = 2049
ALPHABET = Path(__file__).resolve().parents[3] / "src" / "Alias29Alphabet.lean"


def offsets(initial, length):
    n = 1 << length
    return Counter((initial * n + bits) % MOD for bits in range(n))


def tariffs():
    hits = 0
    for name, pos, start, active in (
        ("far", 1024, 37, 4),
        ("middle", 1025, 38, 2),
        ("near", 1, 38, 2),
    ):
        at28 = {0} if name == "near" else {(pos - bit) * 1025 % MOD for bit in (0, 1)}
        first = None
        for t in range(28, 45):
            n = 1 << (t - 28)
            cone = {(1024 + z) % MOD for z in range(n, 2 * n + 1)}
            dest = Counter(at28) if t == 28 else offsets(pos, t - 29)
            if t == 36:
                assert set(dest).isdisjoint(range(n, 2 * n))
            if first is None and not cone.isdisjoint(dest):
                first = t
            if t >= start:
                length = n // 2
                assert sum(dest.values()) == length
                peak = max(dest.values())
                assert peak == (length + MOD - 1) // MOD
                assert Q(peak, length) <= Q(active, 1024)
                if t >= 40:
                    assert Q(peak, length) <= Q(1, 2048) <= Q(active, 3072)
                hits += length
        assert first == start
        factor = Q(active, 6) if name != "near" else Q(1)
        idle = 3 if name != "near" else 1
        used = Q(6, 1024) if name != "near" else Q(1, 512)
        assert factor * idle >= 1 and factor * used == Q(active, 1024)
        print(name, "first cone", first, "tariff per mass at 29", factor * used)
    print("suffixes from 29 at or after the first cone", hits)


def sites(prefix, tail):
    assert 0 <= prefix < 16 << 28 and len(tail) <= 16
    code = (prefix << 16) + int(tail.ljust(16, "0"), 2)
    return tuple((code >> (44 - d)) % MOD for d in range(45))


def words(text, name, size):
    raw = int(re.search(rf"^def {name} : Nat := (0x[\da-fA-F]+)", text, re.M)[1], 16)
    assert 0 < raw < 1 << (16 * size)
    return Counter(tuple((raw >> (16 * i + 4 * j)) & 15 for j in range(4)) for i in range(size))


def losses(with_old):
    text = ALPHABET.read_text()
    middle = words(text, "middle", 1445)
    last = words(text, "last", 2025)
    lost = set()
    cases = [
        (24, middle, (0, 0, 5, 7), (0, 0, 6, 6)),
        (36, last, (0, 1, 4, 7), (0, 0, 6, 6)),
        (40, last, (0, 1, 4, 7), (0, 0, 5, 7)),
    ]
    if with_old:
        cases[1:2] = [
            (28, middle, (0, 1, 3, 8), (0, 0, 4, 8)),
            (32, last, (1, 0, 4, 7), (0, 0, 5, 7)),
            (36, last, (1, 1, 3, 7), (0, 0, 6, 6)),
        ]
    for b, allowed, target, helper in cases:
        assert allowed[target] and allowed[helper]
        lost.update(b + i for i in range(4) if helper[i] < target[i])
    assert lost == {27, 37, 39, 41} | ({29, 32, 36} if with_old else set())
    return lost


def children(paths, d):
    return {(2 * path[d] + direction) % MOD for path in paths for direction in (0, 1)}


def ordinary_draws():
    quiet = (268435904, 268437377, 268437437)
    goal = (512, 1985, 2045)
    releases = (516, 1989, 0)
    send = (50201 << 1) + 1
    for code, z, low in zip(quiet, goal, releases):
        path = sites(code, "")
        assert code >> 28 and path[28] == z and unflagged(path, 0)
        assert [s for s in range(4096) if ((2 << 12) + s) % MOD == z] == [low, low + MOD]
        for word in (low, low + MOD):
            path = sites((send << 12) + word, "")
            assert path[15:17] == (1025, 2)
            assert unflagged(path, 0, 15) and unflagged(path, 16)
    yield quiet
    for i in range(8):
        yield tuple((send << 12) + s + MOD * ((i >> j) & 1) for j, s in enumerate(releases))


def unflagged(path, start, end=28):
    for t in range(start, end):
        if 1 in children([path], t):
            return False
        if t < 27 and 2 * path[t + 1] % MOD == 3:
            return False
    return True


def history(codes=()):
    lost = losses(bool(codes))
    old = [sites(code, "1" if j == 0 else "") for j, code in enumerate(codes)]
    due = (37, 39, 41) + ((29, 32, 36) if codes else ())
    if codes:
        assert [p[28] for p in old] == [512, 1985, 2045]
        for p, t in zip(old, due[3:]):
            assert [v for v in range(28, 44) if 1 in children([p], v)] == [t]
            assert all(p[v] != 0 for v in (28, 32, 36))

    def direct(path, t):
        sibling = 1
        other = (4 * path[t] + 1 - path[t + 1]) % MOD
        return path[t + 1] == sibling or (other == sibling and t not in lost)

    center = sites(0, "")
    far = sites(805308739, "0" + format(129, "08b"))
    middle = sites(805308738, "1" + format(514, "010b"))
    near = sites(805308738, "01" + format(1029, "011b"))
    spare = sites(3 << 28, "")
    carrier = sites(0, "1")
    image = sites(1, "00" + format(1029, "011b"))
    assert near[30:] == image[30:]
    roles = [far, middle, near]
    rest = [spare] * (10 - len(old))
    paths = [center, *roles, *old] + rest
    assert len(paths) == 14
    assert all(direct(center, t) for t in range(27))
    assert not any(direct(a, 27) for a in paths)
    assert not {2, 3} <= children(paths, 28)
    assert [a[29] for a in roles] == [1028, 1027, 1026]
    assert {4, 5, 6, 7} <= children(roles, 29)
    adjusted = [center, far, middle, image, *old, carrier] + rest
    for group in (paths, adjusted):
        assert all(any(direct(a, t) for a in group) for t in range(28, 44))
        for i, t in enumerate(due, 1):
            role = group[i]
            assert all(role[d] not in (0, 1024, 1025) for d in range(28, t))
            assert role[t:t + 2] == (1025, 1)
            others = group[:i] + group[i + 1:]
            assert not any(direct(a, t) for a in others)
            assert not {2, 3} <= children(others, t + 1)
    assert center[44] == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    tariffs()
    history()
    print("first miss 27, visits at 37 39 41, all three individually needed for direct service")
    draws = list(ordinary_draws())
    assert len(set(draws)) == 9
    for codes in draws:
        history(codes)
    print("also at 29 32 36, one unused triple and all eight triples released at 16")
