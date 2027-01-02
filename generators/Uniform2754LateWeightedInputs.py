"""Regenerate the external plan and price files for weighted late rows.

Search uses binary64 proposals. Reprice the selected groups with integers
and fractions, independently of the two diagnostic floats in each record.
"""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path
import platform
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from Uniform2754LateWeightedShare import ceiling, groups, read_plans

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
from pooled_loads import read_bank

SRC = HERE.parent / "src"
CORE = (SRC / "Alias29Pooled.lean").read_text()
BANKS = [read_bank(CORE, k) for k in range(3)]
WALK = (SRC / "Uniform2754LateWeightedWalk.lean").read_text()


@cache
def count(h, m, left=-1, right=0):
    """ChainLateProofCount.count and Cover.legal with the initial interval (-1,0)."""
    size = 1 << h
    if not m:
        return int(right == size)
    total = 0
    for i in range(h):
        step = 1 << (h - i - 1)
        tile = (right + step) // (2 * step)
        lo = max(0, (2 * tile - 1) * step)
        hi = min(size, (2 * tile + 1) * step)
        if left < lo <= right < hi:
            total += count(h, m - 1, right, hi)
    return total


def amounts(j, n):
    # Degree scale is one on these dates. DpPackedCheck tests this separately.
    height = min(11, 45 - j)
    limit = min(10, 43 - j) if j <= 35 else 10
    data = [0] * (n + 1)
    for m in range(3, n + 3):
        degree = m - 2 if height == 11 and m >= 12 else m
        if min(m, 11) > limit and degree <= n:
            data[degree] += count(height, m)
    return data


def scale(k, n):
    pooled = BANKS[k][n]
    positions = (960 * 312, 960 * 100 + 32 * 312, 32 * 100)[k]
    return Fraction(positions * 2**18 * pooled * 10**6 * 2**20, 2**200)


def unit_cap(k):
    # Alias29Distinct slots and the Load.unitCap normalization.
    zm = 2**18 * 4992 * 2160 - (36 * 614407 + 512 * 36 * 82 + 512 * 4992 * 6 * 2)
    base = 39 * 135 * 255**3
    acc = Fraction(2**81 * base * 255**12 * (2**62 // 255**6) * 4002, 2**256)
    return acc * 2**127 * Fraction((745, 820, 828)[k], 29 * zm)


def leaf(j, n):
    return min(Fraction(1), Fraction(2 * n, 2**min(11, 45 - j)))


@cache
def coefficients(n):
    """Floating profile coefficients used only to choose candidate factors."""
    import numpy as np

    mat = np.zeros(((n + 1) * 8, n + 1))
    mat[:, 0] = 1
    idx = np.arange(len(mat))
    for i in range(n):
        rates = np.select([i < idx//2 % 4, i < idx//2 % 4 + idx % 2, i < idx//8], [8, 4, 2], 1)
        mat[:, 1:] += mat[:, :-1] * (rates[:, None] / 2048) * np.arange(1, n + 1)
    return mat


def proposal(j, k, n):
    import numpy as np

    cost = coefficients(n) @ np.array(amounts(j, n), dtype=float)[:, None]
    cost = cost * float(scale(k, n)) * float(unit_cap(k)) * 2 * float(leaf(j, n))
    c = cost[:, 0]
    u, h, z = (np.ceil(x * 4096) / 4096 for x in (c[50]/c[42], c[42]/c[40], c[43]/c[42]))
    idx = np.arange(len(c))
    a, b, d = idx//8, idx//2 % 4, idx % 2
    normalized = c / (u**a * h**b * z**d)
    return u, h, z, normalized[a >= b+d].max()


def pack(cell, vertex):
    shift = max(0, cell.bit_length() - 53)
    if not 0 <= vertex < 128 or shift >= 256 or cell < 0 or cell % (1 << shift):
        raise ValueError("invalid packed field")
    return (cell >> shift) + (shift << 53) + (vertex << 61)


def search(out):
    banks = re.findall(r"\[([0-9]+(?:,[0-9]+){11})\]", WALK)
    if len(banks) != 4:
        raise ValueError("expected four rank banks")
    lines = [row.replace(",", " ") for row in banks]
    rows = []
    for j, k, low, high in groups():
        for n in range(low, high + 1):
            u, h, z, cost = proposal(j, k, n)
            rows.append((j, k, n, int(u*4096), int(h*4096), int(z*4096), cost))
            lines.append(f"{16<<k} {n} {j} {u} {h} {z} {cost}")
    with TemporaryDirectory() as temp:
        exe = Path(temp) / "search"
        # Contraction affects packed cells, not just the diagnostic floats.
        # AArch64 already has fused multiply-add; -mfma is an x86 option.
        flags = ["-ffp-contract=on"]
        if platform.machine().lower() in ("x86_64", "amd64"):
            flags.append("-mfma")
        subprocess.run(["timeout", "60", "clang++", "-std=c++17", "-O3", *flags,
                        HERE / "Uniform2754LateWeightedSearch.cpp", "-o", exe], check=True)
        result = subprocess.check_output(["timeout", "90", exe], input="\n".join(lines)+"\n", text=True)
    stream = iter(result.splitlines())
    with out.open("w", newline="\n") as dest:
        for row in rows:
            dates = []
            for t in reversed(range(row[0] + 1)):
                tag, date, step, ratio, *cells = next(stream).split()
                if tag != "T" or int(date) != t or len(cells) % 3:
                    raise ValueError("unexpected search output")
                bits = 0
                it = map(int, cells)
                for index, value, vertex in zip(it, it, it):
                    bits |= pack(value, vertex) << (68 * index)
                dates.append(f"{step},{ratio},{bits:x}")
            j, k, n, price = next(stream).split()
            if (int(j), int(k), int(n)) != row[:3]:
                raise ValueError("out-of-order search result")
            print(*row, float(price), *reversed(dates), file=dest)
    if next(stream, None) is not None:
        raise ValueError("excess search output")


@cache
def profiles(n):
    """Integer profile coefficients after multiplying degree d by 2048^d."""
    rows = []
    for a in range(n + 1):
        for b in range(4):
            for c in range(2):
                if b + c > a:
                    continue
                v = [1] + [0] * n
                for i in range(n):
                    rate = 8 if i < b else 4 if i < b+c else 2 if i < a else 1
                    for d in range(i + 1, 0, -1):
                        v[d] += d * rate * v[d-1]
                rows.append((a, b, c, v))
    return rows


def envelope(j, n, u, h, z):
    weights = [(d, v * 2048**(n-d)) for d, v in enumerate(amounts(j, n)) if v]
    return max(Fraction(sum(v[d] * w for d, w in weights) * 4096**(a+b+c),
                        u**a * h**b * z**c) for a, b, c, v in profiles(n))


def reprice(plans, out):
    with out.open("w", newline="\n") as dest:
        for j, k, low, high in groups():
            u, h, z, steps = plans[j, k, high]
            for n in range(low, high + 1):
                cap = ceiling(16 << k, n, steps[0])
                price = envelope(j, n, u, h, z)
                charge = scale(k, n) * 2 * leaf(j, n) * unit_cap(k) / 2048**n
                ticks = ceil(charge * price * Fraction(cap, 2**256) * Fraction(1005, 1000)) + 1
                print(j, k, n, high, u, h, z, price.numerator, price.denominator,
                      cap, ticks, file=dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prices-only", action="store_true",
                        help="Read an existing LatePlans.txt and run only exact repricing")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    plans = args.output / "LatePlans.txt"
    prices = args.output / "SharedPrices.txt"
    if not args.prices_only:
        search(plans)
    reprice(read_plans(plans), prices)
    for path in (plans, prices):
        print(sha256(path.read_bytes()).hexdigest(), path.name)


if __name__ == "__main__":
    main()
