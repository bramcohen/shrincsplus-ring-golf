"""Cross-check the four-vertex guard polynomial using Sites §5 columns."""

import re
import sys
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as words


def polynomial(weights, missing, path):
    a, b, c, d = path
    A, B, C, D = (weights[i] if i & missing else 1 for i in path)
    L, M, N = weights[a | b], weights[b | c], weights[c | d]
    return (A * B + L) * (C * D + N) + M * (A * D + A * N + L * D)


def private(masks, missing):
    hits = repeated = 0
    for x in masks:
        repeated |= x & hits
        hits |= x
    return hits == missing and all(x & ~repeated for x in masks)


def main():
    bits = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", words.alphabet(), re.M)[1], 16)
    ranks = Counter()
    for _ in range(255):
        bits, w = divmod(bits, 65536)
        ranks[w % 16, (w // 16) % 16, w // 256] += 1
    assert not bits and sum(ranks.values()) == 255
    outside = [pair for s in (512, 513, 1024, 1025, 1536, 1537)
               for pair in words.columns(s, ranks)]
    # Each coefficient counts at most 6120^4 choices. One evaluation
    # separates all degrees, even bounding the formula by seven products.
    z = 2**64
    assert z > 7 * 6120**4
    checks = 0
    for target, _ in words.columns(0, ranks):
        x, y = words.children(target.opp)
        positions = {target.sib: 1, target.leaf: 2, x: 4, y: 8}
        path = tuple(positions[i] for i in range(4))
        allowed = {0, *path} | {i | j for i, j in zip(path, path[1:])}
        masks = Counter()
        for helper, mult in outside:
            masks[words.mask(helper, target)] += mult
        assert masks.keys() <= allowed and sum(masks.values()) == 6120
        for missing in range(16):
            weights = Counter()
            for mask, count in masks.items():
                if mask & missing:
                    weights[mask & missing] += count * z
            direct = sum(
                prod(weights[i] for i in chosen)
                for h in range(5)
                for chosen in combinations(weights, h)
                if private(chosen, missing)
            )
            assert polynomial(weights, missing, path) == direct
            checks += 1
    print(checks, "target and missing-mask checks passed")


if __name__ == "__main__":
    main()
