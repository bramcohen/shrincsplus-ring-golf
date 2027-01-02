"""Price the low child sums cached by next-window arguments."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_late_tags_2752 import shapes, eligible, erase
from size_late_exact_2752 import S, read_banks


def domain(n, b):
    stage = set(shapes(n, b))
    out = set()
    for shape in stage:
        age, k, x, y, z = shape
        for tags in product((0, 2), (0, 2) if b != 1 and age != 1 else (0,),
                            (0, 2) if age == 3 and z else (0,)):
            r = erase(b, shape + tags)
            if (age == 3 and (2, k, x, y, z) in stage and (not z or tags[2] == 2)
                    and (b <= 7 or not eligible(*shape))):
                r = (2, k, x, y, z, r[5], r[6], 0)
            out.add(r)
    return out


def up(n):
    return [min(n, 4*r) for r in range((n+3)//4 + 1)]


@cache
def rectangular(n, b, j):
    keys = {(1, 0, z, 0) for z in up(n-j)}
    if j <= 5:
        for x in range(min(n, 9)-j+1):
            for tx in (0, 2):
                if b > 1:
                    keys.update((2, x, z, 3*tx) for z in up(n-j-x))
                for y in range(1 if b == 1 else min(n, 9)-j-x+1):
                    for ty in (0, 2) if y else (0,):
                        keys.add((3, x, y, 3*tx+9*ty))
    return keys


def count(n, deck):
    total = Counter()
    peak = Counter()
    for b in range(1, 10):
        states = domain(n, b)
        total["states"] += len(states)*(6 if b == 1 else 2)
        keys = defaultdict(set)
        visits = Counter()
        for age, k, x, y, z, tx, ty, tz in states:
            t = tx + 3*ty + 9*tz
            for j in range(k, min(10, n-x)+1):
                c = S.carry(n, b, age, x, y, z, t, j)
                assert c in rectangular(n, b, j)
                keys[k, j].add(c)
                visits[k, j] += 1
        for f in (1, 2, 3) if b == 1 else (4 if b < 8 else 5,):
            for i in (0, 1):
                page = Counter()
                blocks = defaultdict(Counter)
                for (k, j), cs in keys.items():
                    d = j-k
                    rows = [deck[f].fine.get((i, k, e, d-e), ()) for e in range(d+1)]
                    q = sum(map(len, rows))
                    r = sum(map(bool, rows))
                    m, a, h = visits[k, j], len(cs), len(rectangular(n, b, j))
                    dense = (d+1)*6*(j+1)
                    assert q <= (d+1)*4*(j+1) and a <= h
                    total.update(dict(grouped=m*4*(j+1), plain=m*q, shared=a*q, padded=h*q,
                                      six=a*dense, sixpad=h*dense, weights=m*r, full=m*(d+1)))
                    sizes = Counter(live=a*(d+1), pad=h*(d+1))
                    peak |= sizes
                    blocks[k].update(sizes)
                    page.update(sizes)
                for block in blocks.values():
                    peak |= Counter({"k_"+s: v for s, v in block.items()})
                peak |= Counter({"page_"+s: v for s, v in page.items()})
    return total, peak


def report(label, data):
    print(label, *[f"{k}={data[k]}" for k in sorted(data)], flush=True)


def main():
    deck = read_banks()
    total = Counter()
    peak = Counter()
    for n in range(7, 29):
        local, sizes = count(n, deck)
        total.update(local)
        peak |= sizes
        report(n, local)
    report("total", total)
    report("peak", peak)
    mass = []
    for f in range(1, 6):
        mass.append(max(sum(v for _, _, _, v in deck[f].fine.get((i, k, e, j-k-e), ())).bit_length()
                        for i in (0, 1) for j in range(11) for k in range(j+1) for e in range(j-k+1)))
    size = (max(mass)+247+7)//8
    print("row mass bits", mass, "bytes", size, peak["k_pad"]*size, peak["page_pad"]*size)
    assert total["grouped"] + sum(12*sum(range(1, n+2)) for n in range(7, 29)) == 347967260


if __name__ == "__main__":
    main()
