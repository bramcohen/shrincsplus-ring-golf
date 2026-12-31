"""Re-enumerate short paths and reconstruct each profile by interval unions."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re


def source(name):
    return (Path(__file__).resolve().parents[3] / "src" /
            f"Uniform2752InteriorBandSieve{name}.lean").read_text()


def enumerate_paths(arcs, path=(), prev=-1, hi=0, has_zero=False, gap=0):
    if path and gap + 128 - hi <= 36:
        yield list(path)
    if len(path) == 5:
        return
    first = path[-1]+1 if path else 0
    lo_prev = arcs[first-1][0] if first else -1
    for j in range(first, len(arcs)):
        l, u, age, _ = arcs[j]
        new_gap = gap + max(0, l-hi)
        if new_gap > 36:
            break
        if l <= max(prev, lo_prev) or u <= hi or (has_zero and age == 0):
            continue
        yield from enumerate_paths(arcs, path+(j,), hi if path else -1, u,
                                   has_zero or age == 0, new_gap)


def union_size(gaps, scale):
    pieces = []
    for l, u in gaps:
        length = (u-l)*scale
        if length >= 2049:
            return 2049
        start = (l*scale) % 2049
        end = start + length
        pieces.append((start, min(end, 2049)))
        if end > 2049:
            pieces.append((0, end-2049))
    covered = right = 0
    for l, u in sorted(pieces):
        covered += max(0, u-max(l, right))
        right = max(right, u)
    return covered


def classify(arcs, p):
    gaps = []
    hi = 0
    least = 2
    for j in p:
        l, u, age, _ = arcs[j]
        if hi < l:
            gaps.append((hi, l))
        hi = u
        least = min(least, age)
    if hi < 128:
        gaps.append((hi, 128))
    col = 7*least + (age+1 if hi == 128 else 0)
    eta = int(arcs[p[0]][0] != 0) + int(hi != 128)
    return col, (len(p), sum(u-l for l, u in gaps), eta,
                 [union_size(gaps, 1 << h) for h in range(4, 9)])


def main():
    arcs = literal_eval(source("Chains").split("def arcsL : List Arc :=")[1].split("theorem")[0].strip())
    assert len(arcs) == 69 and arcs == sorted(arcs)
    chunks = [[] for _ in range(69)]
    for p in enumerate_paths(arcs):
        chunks[p[0]].append(p)
    assert not any(chunks[24:])
    text = source("ShortData")
    for j in range(24):
        data = text.split(f"def sl{j} : List (List Nat) :=")[1].split("theorem")[0]
        assert literal_eval(data.strip()) == chunks[j], j
    pieces = {}
    for file in range(6):
        text = source(f"SetsData{file}")
        for k, j, start, n in re.findall(
                r"def pc(\d+) .* := \(\(slOf (\d+)\).drop (\d+)\).take (\d+)", text):
            expr = text.split(f"def L{k} :")[1].split(":=", 1)[1].split("theorem")[0]
            assert int(k) not in pieces
            pieces[int(k)] = int(j), int(start), int(n), literal_eval(expr.strip())
    assert set(pieces) == set(range(44))
    consumed = Counter()
    digest = sha256()
    book = source("ColGroups").split("def profC (")[1].split("def profOf")[0]
    profiles = {repr(literal_eval(t)) for t in re.findall(r"\(\d+, \d+, \d+, \[[^\]]*\]\)", book)}
    assert len(profiles) == 3100
    special = []
    for k in range(44):
        j, start, n, actual = pieces[k]
        assert consumed[j] == start
        paths = chunks[j][start:start+n]
        assert len(paths) == n
        consumed[j] += n
        expected = [[] for _ in range(21)]
        for p in paths:
            c, profile = classify(arcs, p)
            expected[c].append((p, profile))
            if repr(profile) not in profiles:
                assert profile == (3, 0, 0, [0]*5)
                special.append((k, c, p))
        assert expected == actual, k
        digest.update((repr(expected)+'\n').encode())
    assert all(consumed[j] == len(chunk) for j, chunk in enumerate(chunks))
    print('paths', sum(consumed.values()), 'largest', consumed.most_common(1))
    print('piece sizes for sl5', [(k, v[2]) for k, v in sorted(pieces.items()) if v[0] == 5])
    print('special', len(special), special[:3])
    print('SHA256', digest.hexdigest())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    main()
