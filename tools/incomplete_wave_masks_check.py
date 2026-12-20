"""Check aggregated mask counts for every target in both alphabets."""
from collections import Counter
from itertools import product
from pathlib import Path
import re


def mask(x, y):
    return sum((a > b) << i for i, (a, b) in enumerate(zip(x, y)))


def check():
    source = (Path(__file__).resolve().parents[1]/"src/Alias29Alphabet.lean").read_text()
    for name, cap, r in (("middle", 8, 1445), ("last", 7, 2025)):
        data = int(re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", source)[1], 16)
        spec = [w for w in product(range(cap+1), repeat=4) if sum(w) == 12]
        physical = [tuple((data >> (16*i+4*j)) & 15 for j in range(4)) for i in range(r)]
        mult = {w: (k+1)*r//len(spec)-k*r//len(spec) for k, w in enumerate(spec)}
        assert Counter(physical) == mult
        for x in spec:
            direct = Counter(mask(x, y) for y in physical)
            grouped = Counter()
            for y, weight in mult.items():
                grouped[mask(x, y)] += weight
            assert direct == grouped
        print(name, len(spec)*16, "mask counts")


if __name__ == "__main__":
    check()
