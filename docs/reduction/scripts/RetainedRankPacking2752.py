"""Compare polynomial extraction at the corners with the exact-mask recurrence.

Run python3 -I -B docs/reduction/scripts/RetainedRankPacking2752.py
"""
import re
import sys
from collections import Counter
from pathlib import Path
from math import factorial

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeEarly import blocks as blocks


def check_rectangles(book, words):
    # Repeated words need not be adjacent for this comparison.
    n = sum(words.values())
    ones = (65536**n - 1) // 65535
    data = sum(sum(d << (4*j) for j, d in enumerate(word)) << (16*i)
               for i, word in enumerate(words.elements()))
    flags = [[((15+t)*ones - ((data >> (4*j)) & (15*ones))) & (16*ones)
              for t in range(17)] for j in range(4)]
    for target in words:
        expected = blocks.CH.losses(target, words)
        for mask in range(16):
            match = 16*ones
            for j, digit in enumerate(target):
                match &= flags[j][digit if mask >> j & 1 else 16]
            assert match % 65535 == 16*expected[mask], (book, target, mask)
    return 16*len(words)


def inclusive(group, support, force, c, m, last):
    # The five start positions retain their joint distribution over targets.
    def evaluate(base):
        result = 0
        for profile, mult in group.items():
            factors = [a + base * b for a, b in profile]
            free = sum(x for i, x in enumerate(factors[1:]) if support >> i & 1)
            required = factors[force + 1] if force >= 0 else 1
            result += mult * factors[0]**c * free**m * required
        return result

    base = 1 + evaluate(1)
    packed = evaluate(base)
    row = []
    for _ in range(last + 1):
        packed, count = divmod(packed, base)
        row.append(count)
    return row


def profiles(book):
    name, n = blocks.CH.BOOKS[book]
    pattern = r"^def " + name + r" : Nat := 0x([0-9a-f]+)$"
    packed = int(re.search(pattern, blocks.CH.alphabet(), re.M)[1], 16)
    seq = [tuple((packed >> (16*i + 4*j)) % 16 for j in range(4)) for i in range(n)]
    words = blocks.CH.words(book)
    assert Counter(seq) == words
    losses = {w: blocks.CH.losses(w, words) for w in words}
    for d, group in enumerate(blocks.CH.profiles(book)):
        index = {v: j for j, v in enumerate(group)}
        assignments = {w: index[tuple(blocks.CH.profile(losses[w], d, r) for r in range(5))]
                       for w in words}
        ix = sum(assignments[w] << (12*i) for i, w in enumerate(seq))
        assert Counter(assignments[w] for w in seq) == {index[v]: k for v, k in group.items()}
        table = 0
        for v, k in group.items():
            assert 0 < k < 4096 and len(v) == 5
            assert all(0 <= a < 65536 and 0 <= b < 65536 for a, b in v)
            code = k + sum((a + 65536*b) << (12 + 32*i) for i, (a, b) in enumerate(v))
            table += code << (172*index[v])
        yield d, len(group), table, ix


def emit():
    for book, z in enumerate((0, 1, 2, 8)):
        for d, n, table, ix in profiles(book):
            mask = "{" + ",".join(str(i) for i in range(4) if d >> i & 1) + "}" if d else "∅"
            key = f"{book}_{d}"
            print(f"def data{key} : ℕ := {hex(table)}")
            print(f"def indices{key} : ℕ := {hex(ix)}")
            print(f"theorem valid{key} : checkProfile {z} {mask} {n} data{key} indices{key} = true := by")
            print("  decide +kernel\n")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    if sys.argv[1:] == ["--profiles"]:
        emit()
        return
    assert blocks.FIELD == 328 and blocks.LAW == 2**320 and blocks.B == 2048
    assert 2025 * (16 * 2025)**34 * (64 * 2025)**14 < 2**800
    bound = sum(blocks.ceildiv(4**m * 2**320, 4096**m * factorial(m)) * 2048**m
                for m in range(15))
    assert bound < 2**328
    print("field bound", bound)
    checked = rectangles = 0
    for book, support in enumerate((0, 12, 15, 15)):
        n, first, last = blocks.sizes(book)
        words = blocks.CH.words(book)
        assert sum(words.values()) == n
        print("book", book, "words", n, "unique", len(words))
        rectangles += check_rectangles(book, words)
        profiles = blocks.CH.profiles(book)
        for force in [-1, *(i for i in range(4) if support >> i & 1)]:
            law = blocks.law(book, support, force)
            for c in (0, first):
                for m in sorted({0, len(law[c][0]) - 1}):
                    rows = [inclusive(group, support, force, c, m, last) for group in profiles]
                    den = n * (16 * n)**(c + m + int(force >= 0)) * 4096**m * factorial(m)
                    for h, raw in enumerate(zip(*rows, strict=True)):
                        exact = blocks.pack(raw)
                        digits = [blocks.ceildiv(x * 2**320, den) for x in exact]
                        assert sum(x << (328 * i) for i, x in enumerate(digits)) == law[c][h][m]
                        checked += len(digits)
    print("matched threshold counts", rectangles)
    print("matched mask fields", checked)


if __name__ == "__main__":
    main()
