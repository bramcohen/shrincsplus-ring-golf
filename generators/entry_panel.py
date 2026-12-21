"""Generate the 6*(q-1) reduced entry totals and one readCount seed.

    python3 generators/entry_panel.py 7 prices.csv > totals.csv
    python3 generators/entry_panel.py --check-six

Supply a header k,e,l,off,price and one nonnegative integer price (decimal
or hex) for every k+e+l <= q-2 and off in {0,1}, including zeroes. Prices
must upper-bound SixEntryPanel.panelPrice. The seed goes to stderr. Both
the prices and the totals still require Lean certificates.
"""
import argparse
import csv
from functools import lru_cache
from pathlib import Path
import re
import sys


def keys(q):
    for k in range(q - 1):
        for l in range(q - 1 - k):
            for e in range(q - 1 - k - l):
                for off in range(2):
                    yield k, e, l, off


def read_prices(q, stream):
    missing = set(keys(q))
    prices = {}
    reader = csv.reader(stream)
    if next(reader, None) != ["k", "e", "l", "off", "price"]:
        raise ValueError("expected k,e,l,off,price header")
    for k, e, l, off, price in reader:
        key = tuple(map(int, (k, e, l, off)))
        value = int(price, 0)
        if key not in missing or value < 0:
            raise ValueError(f"duplicate or invalid price at line {reader.line_num}")
        missing.remove(key)
        prices[key] = value
    if missing:
        raise ValueError(f"missing {len(missing)} prices, first {min(missing)}")
    return prices


@lru_cache(None)
def coefficients(n, y):
    """Expand integerBlock for the reduced window with n=q-k, x=0.

    At b=7 the denominator is 4096. Each nonempty palette has tag 2,
    so its first slot uses color 4, the next 2, and the rest 1.
    """
    poly = {(0, 0): 1}
    for age, count in ((2, y), (3, n - y)):
        for slot in range(count):
            t = (4, 2)[slot] if slot < 2 else 1
            early = 0 if age == 2 and t != 4 else 2 * t
            late = 2 * t if age == 2 else 2
            out = poly.copy()
            for (e, l), c in poly.items():
                out[e + 1, l] = out.get((e + 1, l), 0) + early * c
                out[e, l + 1] = out.get((e, l + 1), 0) + late * c
            poly = out
    return poly


def totals(q, prices):
    for k in range(q - 1):
        n = q - k
        for y in range(3):
            sums = [0, 0]
            for (e, l), c in coefficients(n, y).items():
                if e + l > n - 2:
                    continue
                weight = c * 4096 ** (q - e - l) * 23120 ** (n - e - l)
                for off in range(2):
                    sums[off] += weight * prices[k, e, l, off]
            for off, total in enumerate(sums):
                yield k, y, off, total


def pack(value):
    """Use SixSeed's 34 significant bits in the 35-bit readCount field."""
    shift = max(0, value.bit_length() - 34)
    mantissa = (value + (1 << shift) - 1) >> shift
    if mantissa == 1 << 34:
        mantissa >>= 1
        shift += 1
    if shift >= 1 << 13:
        raise OverflowError("readCount exponent exceeds 13 bits")
    return mantissa | (shift << 35)


def seed(rows):
    maxima = {}
    for k, _, off, total in rows:
        index = 2 * k + off
        maxima[index] = max(maxima.get(index, 0), total)
    return sum(pack(v) << (48 * i) for i, v in maxima.items())


def check_six():
    src = Path(__file__).resolve().parents[1] / "src"
    prefix = "Uniform2754ChainRadiusProofJointShiftLightSix"
    paid = (src / (prefix + "Paid.lean")).read_text(encoding="utf-8")
    encoded = (src / (prefix + "Seed.lean")).read_text(encoding="utf-8")
    prices = dict.fromkeys(keys(6), 0)
    pattern = r"\| (\d+),(\d+),(\d+),(true|false) => (\d+) <<< (\d+)"
    matches = re.findall(pattern, paid)
    if len(matches) != 54:
        raise ValueError("unexpected SixPaid table shape")
    for k, e, l, off, m, b in matches:
        prices[int(k), int(e), int(l), int(off == "true")] = int(m) << int(b)
    word = int(re.search(r"sixSeed : CountFee := readCount (0x\w+)", encoded)[1], 16)
    rows = list(totals(6, prices))
    for k, y, off, total in rows:
        cell = (word >> (48 * (2 * k + off))) % (1 << 48)
        if total > (cell % (1 << 35)) << (cell >> 35):
            raise ValueError(f"SixSeed exceeded at {(k, y, off)}")
    if word != seed(rows):
        raise ValueError("packed word differs from SixSeed")
    print(f"All {len(rows)} totals covered. Packed word matches SixSeed exactly.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="?", choices=range(3, 29))
    parser.add_argument("prices", nargs="?", type=Path)
    parser.add_argument("--check-six", action="store_true")
    args = parser.parse_args()
    if args.check_six:
        check_six()
        return
    if args.q is None or args.prices is None:
        parser.error("supply q and prices.csv or --check-six")
    with args.prices.open(newline="", encoding="utf-8") as stream:
        prices = read_prices(args.q, stream)
    rows = list(totals(args.q, prices))
    word = seed(rows)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("k", "y", "off", "total"))
    writer.writerows(rows)
    print(f"readCount {word:#x}", file=sys.stderr)


if __name__ == "__main__":
    main()
