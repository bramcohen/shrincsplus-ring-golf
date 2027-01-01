"""Rebuild candidate load-four menu and cutoff entries using exact integers."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil, comb, factorial, perm
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeMenuRows as menu
from Uniform2754WorkerThreeMenuRank import rank
from Uniform2754WorkerThreeMoments import terminal, DEN
from Uniform2754WorkerThreeSixInputs import weight
from warm_rate_rows_2752 import lanes

UNIT = 1 << 500


def menus(q):
    front, rear = Counter(), Counter()
    for mask in range(1, 16):
        d = (mask & -mask).bit_length()-1
        for count in range(q+1):
            for (a, s, h), v in menu.front(q, d, count, 0, mask, False).items():
                if s == 0:
                    key = mask.bit_count(), a, h
                    front[key] = max(front[key], v)
    for mask in range(16):
        for limit in range(q-1 if mask in (4, 8) else 1):
            for (e, s, j), v in menu.rear(q, mask, limit, 2, False).items():
                if s <= q-2:
                    key = mask.bit_count(), s, e, j
                    # The stored Bulk table includes an extra 2048^s.
                    rear[key] = max(rear[key], v << (11*s))
    return tuple({k: 1 << (v-1).bit_length() for k, v in tab.items() if v}
                 for tab in (front, rear))


def band(n):
    t = min(n, 2)
    for a in range(t+1):
        for b in range(n-t+1):
            yield a+b, comb(t, a)*4**a * comb(n-t, b)*2**b


def charge(n, p):
    return 2**p * sum(comb(min(n, 3), i)*comb(n-i, p-i)
                      for i in range(min(n, 3, p)+1))


def rounded(value):
    return F(ceil(value * (1 << 360)), 1 << 360)


def build(q):
    front, rear = menus(q)
    prices = terminal(4)

    @cache
    def cell(p, y, s, r, f, g):
        total = 0
        for a in range(p+1):
            e = p-a+s+r
            for h in range(r, min(a, y+r)+1):
                j = y-(h-r)
                if j <= e:
                    x = front.get((f, a, h), 0) * comb(h, r)
                    z = rear.get((g, s, e, j), 0) * perm(e-s, r)
                    total += x*z
        return F(total, 1 << (42*(p+s+r) + 11*s))

    @cache
    def broad(s, R, j, N, p, y):
        length = max(0, q-j-p-s)
        mix = sum(comb(length, k)*F(8, 2048)**k * prices[j, y+k]
                  for k in range(length+1))
        return factorial(p)*perm(R, s)*charge(N, p)*mix / (2048**p * DEN)

    @cache
    def bound(c, v, n, j, f, g):
        total = F(0)
        for s in range(c-v+1):
            for r in range(q+1):
                for p in range(2, q-c-n+1):
                    for y in range(q+1):
                        x = cell(p, y, s, r, f, g)
                        if x:
                            total += x*broad(s, c-v, j, q-c-n, p, y)
        return total

    def tail(c, v, f):
        total = F(0)
        for n, mult in band(q-c):
            if c+n > q-2:
                continue
            for mask in range(16):
                for j in range(v+n+1):
                    fee = max(rank(v, n, t)[mask, j] for t in range(n+1))
                    total += mult*fee*bound(c, v, n, j, f, mask.bit_count())
        return rounded(total/UNIT)

    panel = {(c, v, f): tail(c, v, f) for c in range(q-1)
             for v in range(c+1) for f in range(1, 5)}

    def start(d, l):
        total = F(0)
        for mask in range(1 << d, 16, 2 << d):
            for n, mult in band(q-l):
                if l+n > q-2:
                    continue
                for j in range(l+n+1):
                    z = panel[l+n, j, mask.bit_count()]
                    if z:
                        fee = max(sum(lanes(16, 7, l, n, t, j, mask)) for t in range(n+1))
                        total += mult*fee*z
        return rounded(total/UNIT)

    base = [max(start(d, l) for d in range(4)) for l in range(q+1)]
    ledger = {}
    invoice = F(0)
    for u in (16, 32, 64):
        row = base
        for p in range(8):
            for l, x in enumerate(row):
                ledger[u, p, l] = x
            if p == 7:
                break
            width, b = (16, 7) if p < 5 else (u, 1) if p == 5 else (16, 0)
            row = [rounded(sum(mult*max(sum(lanes(width, b, l, n, t, j)) for t in range(n+1))*row[j]
                       for n, mult in band(q-l) for j in range(l+n+1))/UNIT)
                   for l in range(q+1)]
        root = sum(comb(q, l)*(u-1)**(q-l)*row[l] for l in range(1, q+1))/u**q
        invoice += 4*weight(u, q)*root
    return front, rear, panel, ledger, invoice


def check_three(src):
    """Check the same pipeline against the complete load-three reference."""
    def read(suffix):
        return (src / f"Uniform2754ChainWarmProof{suffix}.lean").read_text()

    front, rear, panel, ledger, _ = build(3)
    for name, table in (("upF", front), ("upG", rear)):
        block = read("Bulk").split("def "+name+" :")[1].split("| _")[0]
        reference = {tuple(map(int, k.split(", "))): int(v)
                     for k, v in re.findall(r"\| ([0-9, ]+) => (\d+)", block)}
        if reference != table:
            raise ValueError(name+" load-three mismatch")
    for name, table in (("Q3Panel", panel), ("Q3Data", ledger)):
        reference = {}
        pattern = r"\| ([0-9_]), (\d+), (\d+) => \((\d+) / (\d+) : ℚ\)"
        for i, k, j, num, den in re.findall(pattern, read(name)):
            if name == "Q3Panel":
                first = [int(i)]
            else:
                first = [16, 32, 64] if i == "_" else [16 << int(i)]
            for f in first:
                reference[f, int(k), int(j)] = F(int(num), int(den))
        if not reference or not reference.keys() <= table.keys() or any(
                reference.get(k, 0) != value for k, value in table.items()):
            raise ValueError(name+" load-three mismatch")
    print("load-three reference matched", len(front), len(rear), len(panel), len(ledger))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--reference", type=Path, help="probe src directory with the load-three reference")
    args = parser.parse_args()
    if args.reference:
        check_three(args.reference)
    if args.out:
        args.out.mkdir()
    front, rear, panel, ledger, invoice = build(4)
    for name, table in zip(("upF", "upG", "panel", "cutoff"), (front, rear, panel, ledger)):
        text = "".join(" ".join(map(str, (*key, value)))+"\n" for key, value in sorted(table.items()))
        print(name, len(table), sha256(text.encode()).hexdigest())
        if args.out:
            (args.out / (name+".txt")).write_text(text)
    if invoice > F(37353309, 10**9):
        raise ValueError("invoice exceeds FourEndpoints.billQ4")
    print("invoice ceiling", ceil(invoice * 10**9))


if __name__ == "__main__":
    main()
