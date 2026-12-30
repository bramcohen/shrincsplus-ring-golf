"""Replay the two outward law bounds for the width 32, load 29 row."""
import argparse
from functools import cache, lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import RetainedCompact2752 as compact

B = compact.B


def width(c, m):
    return max(8, 62 - 3*c - 2*m)


def code(x, w):
    e = max(0, x.bit_length() - w)
    assert 0 <= e < 512
    return (e << w) + (x >> e)


def expand(x, w, up):
    e, q = divmod(code(x, w), 1 << w)
    low = q << e
    high = ((q + 1) << e) - 1
    assert low <= x <= high <= 2*x
    return high if up else low


def packed(v, w, up):
    return sum(expand((v >> (B.FIELD*i)) & B.MASK, w, up) << (B.FIELD*i) for i in range(16))


def witnesses():
    for book, mask in enumerate((0, 12, 15, 15)):
        for force in [-1, *(i for i in range(4) if mask >> i & 1)]:
            for c, row in enumerate(B.law(book, mask, force)):
                for m in range(len(row[0])):
                    w = width(c, m)
                    codes = sum(code((col[m] >> (B.FIELD*i)) & B.MASK, w) << ((w+9)*(16*h+i))
                                for h, col in enumerate(row) for i in range(16))
                    yield book, force, c, m, codes


def emit_table(key, book, force, values):
    def tree(a, b):
        if a+1 == b:
            return hex(values[a])
        mid = (a+b)//2
        return f"(if i < {mid} then {tree(a, mid)} else {tree(mid, b)})"
    size, before, after = B.sizes(book)
    count = len(values)
    m = count // (before+1)
    assert m * (before+1) == count
    f = "none" if force == -1 else f"(some {force})"
    print(f"def t{key} (i : ℕ) : ℕ := {tree(0, count)}")
    print(f"def r{key} := cell poly{book} {size} {after+1} {m} {f} t{key}")
    def join(a, b):
        if b-a <= 4:
            label = f"s{key}_{a}"
            print(f"theorem {label} : segment r{key} {a} {b-a} = true := by decide +kernel")
            return label
        k = (a+b)//2
        return f"(@segment_append r{key} {a} {k-a} {b-k} {join(a, k)} {join(k, b)})"
    a = 0
    term = join(a, count)
    print(f"theorem checked{key} : segment r{key} {a} {count-a} = true :=")
    print(f"  {term}\n")

def tables():
    groups = {}
    for book, force, c, m, codes in witnesses():
        values = groups.setdefault((book, force), [])
        order = 1 if book == 0 else 15 - int(force >= 0)
        assert len(values) == c*order + m
        values.append(codes)
    assert len(groups) == 14
    for key, ((book, force), values) in enumerate(groups.items()):
        emit_table(key, book, force, values)


def replay(weight):
    # The layer cache needs a separate key for each direction.
    law, layer, value = B.law, B.layer, B.value

    @cache
    def table(up, book, mask, force):
        return [[[packed(x, width(c, m), up) for m, x in enumerate(col)] for col in row]
                for c, row in enumerate(law(book, mask, force))]

    @lru_cache(maxsize=2048)
    def layers(up, *args):
        B.law = lambda *key: table(up, *key)
        try:
            return layer.__wrapped__(*args)
        finally:
            B.law = law

    def directed(u, q, j, cap, up, *args):
        B.layer = lambda *key: layers(up, *key)
        try:
            return value(u, q, j, cap, up, *args)
        finally:
            B.layer = layer

    B.value = directed
    try:
        return list(compact.replay(32, 29, weight))
    finally:
        B.value = value


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--tables", action="store_true")
    args = parser.parse_args()
    if args.tables:
        tables()
        return
    assert 2*sum(B.ceildiv(B.LAW * 4**k, 4096**k * B.factorial(k)) * 2048**k
                 for k in range(15)) < 1 << B.FIELD
    w = compact.early.weights()[32, 29]
    original = {r["middle"]: r for r in compact.replay(32, 29, w)}
    rows = replay(w)
    for r in rows:
        old = original[r["middle"]]
        assert r["new"] == old["new"]
        for (h, l), (a, b) in zip(compact.active(r), compact.active(old), strict=True):
            assert 0 <= l <= b <= a <= h
        compact.check(r, w, report=not args.lean)
    if args.lean:
        compact.emit(rows)
    else:
        sizes = [len(format(v, "x")) for *_, v in witnesses()]
        print("rows", len(sizes), "hex digits", sum(sizes))


if __name__ == "__main__":
    main()
