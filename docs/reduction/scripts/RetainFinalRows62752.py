"""Convert exact terminal subtotals to proofs over contiguous mass-list windows."""
from fractions import Fraction
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainFinalWindows62752 import ROOT, subtotals, check, deck, weight
from RetainCards62752 import NS


def preface(imports):
    return "".join(f"import {m}\n" for m in imports) + f"""
namespace {NS}
open RetainBatch2752 Check6
set_option maxHeartbeats 70000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536

"""


def label(band):
    return "direct7" if band == 7 else f"targets6_{band}"


def prices(band):
    return f"(price 16 complete.read {str(band == 7).lower()})"


def piece(band, first, count):
    data = subtotals(band)
    assert 0 <= first < len(data) and count > 0
    last = min(len(data), first+count)
    total = sum(data[first:last])
    return f"""theorem slice{band}_{first} :
    window {prices(band)} {label(band)} {first} {last-first} = {total} := by
  decide +kernel

"""


def parts(band, count, size):
    assert count > 0 and size > 0
    starts = list(range(0, len(subtotals(band)), count))
    for i in range(0, len(starts), size):
        yield f"RetainSlice{band}_{starts[i]}_62752", starts[i:i+size]


def slices(band, starts, count):
    dep = "RetainSeventh62752" if band == 7 else f"RetainSixthBand{band}62752"
    imports = [dep, "RetainProfileTree62752", "RetainReadScore62752", "RetainWindows2752"]
    return (preface(imports) + "".join(piece(band, i, count) for i in starts)
            + f"end {NS}\n")


def merge(band, count, size):
    imports = [mod for mod, _ in parts(band, count, size)]
    data = subtotals(band)
    s = preface(imports)
    start = 0
    suffix = sum(data)
    for first in reversed(range(0, len(data), count)):
        name = f"suffix{band}_{first}"
        s += f"""private theorem {name} :
    value {prices(band)} ({label(band)}.drop {first}) = {sum(data[first:])} :=
"""
        if first+count >= len(data):
            s += f"  window_last slice{band}_{first} (by decide +kernel)\n\n"
        else:
            s += f"  window_step slice{band}_{first} suffix{band}_{first+count}\n\n"
    return s + f"""theorem bandSum{band} :
    value {prices(band)} {label(band)} = {suffix} :=
  window_start suffix{band}_{start}

end {NS}
"""


def integer_bound():
    amount, _ = check()
    data = (ROOT/"src"/"Alias29Pooled.lean").read_text()
    pool = int(re.search(r"if k = 0 then \[([0-9, ]+)\]", data)[1].split(",")[6])
    denominator = 4233566932182983561830534051091732347198977301038435044941933865368420008067072
    atom = 13259844660446897677660399132889935970306396484375 * 223142400
    assert Fraction(atom*pool, denominator) == weight(16, 6)
    unit = 2**192*deck(16, 7, 6)
    factor, remainder = divmod(deck(16, 1, 6), deck(16, 7, 6))
    assert not remainder
    target = 218599*(denominator*unit)//(10**9*(atom*pool))
    assert amount <= factor*target
    return amount


def total():
    amount = integer_bound()
    imports = [f"RetainBandSum{i}62752" for i in range(1, 8)]
    return preface(imports + ["RetainFinalBatch62752"]) + f"""theorem score16 :
    score complete direct7 checked6 = {amount} := by
  rw [score_read, checked6, bandSum7]
  simp only [append_eq, bandSum1, bandSum2, bandSum3, bandSum4, bandSum5, bandSum6]
  simp only [targets6_0, value, Nat.zero_add]
  decide +kernel

end {NS}
"""


if __name__ == "__main__":
    count, size = map(int, sys.argv[1:3])
    output = sys.argv[3] if len(sys.argv) > 3 else None
    for band in range(1, 8):
        for mod, starts in parts(band, count, size):
            if not output:
                print(mod)
            elif output == mod:
                print(slices(band, starts, count), end="")
                break
        if output == f"RetainBandSum{band}62752":
            print(merge(band, count, size), end="")
        elif not output:
            print(f"RetainBandSum{band}62752")
    if not output:
        print("RetainScore1662752")
    elif output == "RetainScore1662752":
        print(total(), end="")
