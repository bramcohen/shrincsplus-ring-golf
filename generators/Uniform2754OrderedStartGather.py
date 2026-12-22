"""Generate the packed roster and rounded dot product for the ordered line.

The integer stream has one pair U V per line in decimal. Zero products
may be omitted. Read the physical interpretation in OrderedStartSum.md.
"""

import argparse
import csv
import gzip
import hashlib
from collections import defaultdict
from pathlib import Path


def group(path):
    bins = [0] * 4096
    direct = 0
    count = 0
    digest = hashlib.sha256()
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as rows:
        for line in rows:
            digest.update(line)
            x, y = map(int, line.split())
            if x < 0 or y < 0:
                raise ValueError("Expected nonnegative prefix and suffix integers")
            if not (x and y):
                continue
            shift = max(0, x.bit_length() - 12)
            index = (x - 1) >> shift
            bins[index] += y << shift
            direct += x * y
            count += 1
    charged = sum((i + 1) * b for i, b in enumerate(bins))
    if not 0 < direct <= charged:
        raise ValueError("Bounds failed on the integer dot product")
    print(f"terms {count}  direct {direct}  charged {charged}")
    print(f"{digest.hexdigest()}  uncompressed-pairs")
    return list(enumerate(bins, 1))


def roster(path):
    winners = defaultdict(int)
    with path.open(newline="") as source:
        for row in csv.DictReader(source):
            if row["via"] != "ordered":
                continue
            u, n, t, j, m = (int(row[x]) for x in ("u", "q", "t", "j", "leanM"))
            k = (16, 32, 64).index(u)
            if not (29 <= n <= 53 and 0 <= j < 26 and t == j + 1 and 0 <= m < 9):
                raise ValueError(f"Out of range cell {k, n, j, m}")
            mask = 1 << (9 * j + m)
            if winners[k, n] & mask:
                raise ValueError(f"Duplicate cell {k, n, j, m}")
            winners[k, n] |= mask
    if sum(v.bit_count() for v in winners.values()) != 5716:
        raise ValueError("Expected 5716 winning cells")
    return winners


def emit_roster(path, target):
    rows = roster(path)
    data = "".join(f"  | {k}, {n} => 0x{bits:x}\n" for (k, n), bits in sorted(rows.items()))
    target.write_text("""import Uniform2754OrderedStartTicks

namespace Uniform2754.PriceBridge.Deep.Start.Ordered
open Finset
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000

def flags : ℕ → ℕ → ℕ
""" + data + """  | _, _ => 0

def cells (k : Fin 3) (n : ℕ) : Finset (ℕ × Fin 9) :=
  ((range 26) ×ˢ univ).filter fun z => (flags k.val n).testBit (9*z.1+z.2.val)

def count (k : Fin 3) := ∑ n ∈ Icc 29 53, (cells k n).card

def booked (k : Fin 3) :=
  ∑ n ∈ Icc 29 53, ∑ z ∈ cells k n, ticks k n z.1 z.2

theorem cellCount : (∑ k, count k) = 5716 := by decide +kernel
theorem allocation : (∑ k, booked k) = 376943650 := by decide +kernel

#print axioms cellCount
#print axioms allocation
end Uniform2754.PriceBridge.Deep.Start.Ordered
""")

def emit_buckets(rows, target):
    if len(rows) != 4096 or any(not 0 <= n < 2**256 for _, n in rows):
        raise ValueError("Expected 4096 unsigned 256-bit entries")
    total = sum(i * n for i, n in rows)
    words = [
        sum(rows[64 * i + j][1] << (256 * j) for j in range(64))
        for i in range(64)
    ]
    data = "".join(f"  | {i} => 0x{word:x}\n" for i, word in enumerate(words))
    prefix = """import Uniform2754OrderedStartDirected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset OrderedViews
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000

namespace Start.Pooled
def table : ℕ → ℕ
"""
    code = """  | _ => 0

def bucket (j : ℕ) := (table (j / 64) >>> (256 * (j % 64))) % 2^256

theorem checked : invoice bucket = TOTAL := by decide +kernel

theorem limit : value (invoice bucket) ≤ TICKS / 2^20 := by
  rw [checked]
  decide +kernel

#print axioms checked
#print axioms limit
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
"""
    ticks = -(-total // 2**240)
    target.write_text(prefix + data + code.replace("TOTAL", str(total)).replace("TICKS", str(ticks)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cells", type=Path)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    emit_roster(args.cells, args.out / "Uniform2754OrderedStartRoster.lean")
    emit_buckets(group(args.pairs), args.out / "Uniform2754OrderedStartBucket.lean")
