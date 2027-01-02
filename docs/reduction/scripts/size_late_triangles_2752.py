"""Check packed total-degree updates against the scalar rate triangles."""
from collections import Counter, defaultdict
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_late_children_2752 import S, domain
from size_late_exact_2752 import I


def check(rows, limit, total, peaks):
    # Prefixes in consumption order represent suffixes of the rate list.
    width = max(prod(1+a+b for a, b in row) for row in rows).bit_length()
    step = (limit+1)*width
    modulus = 1 << ((limit+1)*step)
    mask = (1 << width)-1
    peaks |= Counter(width=width, bits=(limit+1)*step)
    todo = {row[:i] for row in rows for i in range(1, len(row)+1)}
    total.update(rows=len(rows), nodes=len(todo))
    packed = {(): 1}
    for key in sorted(todo, key=len):
        a, b = key[-1]
        parent = packed[key[:-1]]
        child = (parent + ((parent*(b+(a << width))) << step)) % modulus
        packed[key] = child
        m = min(limit, len(key))
        terms = m*(m+1)//2
        for v in a, b:
            if v:
                kind = "one" if v == 1 else "shift" if v & (v-1) == 0 else "mul"
                total[kind] += terms
                if not (v & (v-1)):
                    total["power_terms"] += 1
                else:
                    total["other_terms"] += 1
    for row in rows:
        q = packed[row]
        # Check a full word, including the zero padding and unused degrees.
        expected = 0
        for d, line in enumerate(I.triangle(list(reversed(row)), limit)):
            for e, v in enumerate(line):
                assert 0 <= v <= mask
                expected |= v << (d*step + e*width)
                total["digits"] += 1
        assert expected == q
    peaks |= Counter(chain=((limit+1)*step)*(1+max(map(len, rows))))


def measure(n):
    total = Counter()
    peaks = Counter()
    for b in range(1, 10):
        states = domain(n, b)
        for u in (16, 32, 64) if b == 1 else (16,):
            old, den = S.grid(u, b)
            groups = defaultdict(set)
            for age, k, x, y, z, _, ty, tz in states:
                r = I.bands(den//2048, old, n-k-x, age, y, z, 3*ty+9*tz)
                groups[k].add(tuple(reversed(r)))
            for k, rows in groups.items():
                check(rows, 10-k, total, peaks)
    return total, peaks


def main():
    total, peaks = Counter(), Counter()
    for n in range(7, 29):
        stats, sizes = measure(n)
        total.update(stats)
        peaks |= sizes
        print(n, stats["rows"], stats["nodes"], stats["digits"], sizes["bits"], flush=True)
    for item in total, peaks:
        print(*[f"{key}={item[key]}" for key in sorted(item)])


if __name__ == "__main__":
    main()
