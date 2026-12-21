"""Generate the reduced entry totals and one readCount seed.

    python3 generators/entry_panel.py 7 prices.csv > totals.csv
    python3 generators/entry_panel.py 7 prices.csv --lean > Entry7.lean
    python3 generators/entry_panel.py --check-six

Supply a header k,e,l,off,price and one nonnegative integer price (decimal
or hex) for every k+e+l <= q-slots (default slots=2) and off in {0,1}, including zeroes. Prices
must upper-bound SixEntryPanel.panelPrice. The seed goes to stderr. Both
the prices and the totals still require Lean certificates.
"""
import argparse
import csv
from functools import lru_cache
from pathlib import Path
import re
import sys


def keys(q, slots=2):
    for k in range(q + 1 - slots):
        for l in range(q + 1 - slots - k):
            for e in range(q + 1 - slots - k - l):
                for off in range(2):
                    yield k, e, l, off


def read_prices(q, stream, slots=2):
    missing = set(keys(q, slots))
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


def totals(q, prices, slots=2):
    for k in range(q + 1 - slots):
        n = q - k
        for y in range(min(2, n) + 1):
            sums = [0, 0]
            for (e, l), c in coefficients(n, y).items():
                if e + l > n - slots:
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


def lean_nat(value):
    """Keep exact powers of two out of the decimal literal."""
    if not value:
        return "0"
    shift = (value & -value).bit_length() - 1
    if shift < 16:
        return str(value)
    return f"{value >> shift} <<< {shift}"


def emit_lean(q, prices, word):
    """Print a standalone seed proof. PriceSlice remains a separate obligation."""
    ns = ("Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam."
          "PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later")
    print("import Uniform2754ChainRadiusProofJointShiftLightSixEntryTable")
    print("\n-- Generated by generators/entry_panel.py --lean. UNTESTED.")
    print(f"namespace {ns}")
    print(f"namespace Six.TaggedOK.Entry{q}")
    print("noncomputable section\nset_option Elab.async false")
    print("set_option maxHeartbeats 35000000\nset_option maxRecDepth 44000")
    print("set_option exponentiation.threshold 1500000\n")
    for k in range(q - 1):
        print(f"def prices{k} : ℕ → ℕ → Bool → ℕ")
        for l in range(q - 1 - k):
            for e in range(q - 1 - k - l):
                for off, flag in enumerate(("false", "true")):
                    price = prices[k, e, l, off]
                    if price:
                        print(f"  | {e}, {l}, {flag} => {lean_nat(price)}")
        print("  | _, _, _ => 0\n")
    print("def prices : EntryPrices")
    for k in range(q - 1):
        print(f"  | {k} => prices{k}")
    print("  | _ => fun _ _ _ => 0\n")
    print(f"def word : ℕ := {word:#x}\n")
    for k in range(q - 1):
        print(f"theorem seed{k} : SeedSlice {q} prices word ⟨{k}, by decide⟩ := by")
        print("  unfold SeedSlice")
        print("  intro y off")
        print("  fin_cases y <;> cases off <;> decide +kernel\n")
    print(f"theorem seeds : ∀ k, SeedSlice {q} prices word k := by")
    print("  intro k\n  fin_cases k")
    for k in range(q - 1):
        print(f"  · exact seed{k}")
    print("\n#print axioms seeds\nend")
    print(f"end Six.TaggedOK.Entry{q}\nend {ns}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="?", choices=range(3, 29))
    parser.add_argument("prices", nargs="?", type=Path)
    parser.add_argument("--check-six", action="store_true")
    parser.add_argument("--lean", action="store_true", help="emit a Lean SeedSlice module")
    parser.add_argument("--slots", type=int, choices=(0, 1, 2), default=2,
                        help="minimum remaining row budget, default 2")
    args = parser.parse_args()
    if args.lean and args.slots != 2:
        parser.error("SeedSlice covers slots=2 only. Omit --lean for other cutoffs.")
    if args.check_six:
        check_six()
        return
    if args.q is None or args.prices is None:
        parser.error("supply q and prices.csv or --check-six")
    with args.prices.open(newline="", encoding="utf-8") as stream:
        prices = read_prices(args.q, stream, args.slots)
    rows = list(totals(args.q, prices, args.slots))
    word = seed(rows)
    if args.lean:
        emit_lean(args.q, prices, word)
        return
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("k", "y", "off", "total"))
    writer.writerows(rows)
    print(f"readCount {word:#x}", file=sys.stderr)


if __name__ == "__main__":
    main()
