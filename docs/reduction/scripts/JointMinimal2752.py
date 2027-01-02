"""Enumerate geometrically viable guard words for JointMinimal2752."""
import ast
from functools import reduce
from itertools import combinations_with_replacement, product
from operator import or_
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DISTANCES = (512, 513, 1024, 1025, 1536, 1537, 0)
DIRECTIONS = tuple(product(range(2), repeat=2))


def ranks():
    source = (ROOT / "src/Alias29ContactsRanks.lean").read_text()
    weights = ast.literal_eval(source.split("def weights12 : List Nat := ")[1].splitlines()[0])
    assert len(weights) == 165 and sum(weights) == 255
    for i, weight in enumerate(weights):
        if weight:
            a, b = divmod(i + (i >= 153), 14)
            yield a, b, 22 - a - b


def masks(target, u, v, d, words):
    """GuardS, GuardT and the two GuardR or GuardX tests at a fixed target."""
    for e, b in DIRECTIONS:
        mid = (2 * d + e) % 2049
        opp = (2 * d + 1 - e) % 2049
        leaf = (2 * mid + b) % 2049
        sib = (2 * mid + 1 - b) % 2049
        children = {(2 * mid + i) % 2049 for i in range(2)}
        left = 2 * (1 - u) in children
        right = 2 * (1 - u) + 1 in children
        for word in words:
            s = leaf == 2 * u + 1 - v or (sib == 2 * u + 1 - v and target[1] <= word[1])
            t = (leaf == 2 * u + v and target[2] <= word[2]) or (
                sib == 2 * u + v and word[1] == 13 and target[2] == 0)
            r = mid == 1 - u or (opp == 1 - u and target[0] <= word[0])
            yield s + 2 * t + 4 * (r or left) + 8 * (r or right)


def viable(profiles, n):
    found = set()
    for profile in profiles:
        centers = {0}
        for _ in range(n):
            centers = {c | m for c in centers for m in profile[-1]}
        if n == 2:
            assert centers == {c | m for c in centers for m in profile[-1]}
        for h in range(5):
            for word in combinations_with_replacement(range(6), h):
                if word in found:
                    continue
                for seq in product(*(profile[i] - {0} for i in word)):
                    union = reduce(or_, seq, 0)
                    deleted = [reduce(or_, seq[:i] + seq[i + 1:], 0) for i in range(h)]
                    if any(c | union == 15 and all(c | x != 15 for x in deleted) for c in centers):
                        found.add(word)
                        break
    return sorted(found, key=lambda w: (len(w), w))


def main():
    words = tuple(ranks())
    profiles = {tuple(frozenset(masks(t, u, v, d, words)) for d in DISTANCES)
                for u, v in DIRECTIONS for t in words}
    assert len(profiles) == 24
    for n in range(3):
        found = viable(profiles, n)
        counts = tuple(sum(len(w) == h for w in found) for h in range(5))
        assert counts == ((0, 0, 1, 22, 24) if n == 0 else (1, 6, 18, 16, 0))
        print(n, counts, len(found))
        for w in found:
            print(n, len(w), *w)


if __name__ == "__main__":
    main()
