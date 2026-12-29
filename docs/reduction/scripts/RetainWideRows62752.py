"""Check the last two width sums against the rounded natural targets at load six."""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainFinalRows62752 import ROOT, NS
from RetainFinalWindows62752 import price, deck, weight


def source(u, b):
    return f"RetainWideInput{u}62752" if b == 7 else f"RetainWideBand{u}_6{b}62752"


def label(b):
    return "direct7" if b == 7 else f"targets6_{b}"


def read(root, u, b):
    text = (root / (source(u, b)+".lean")).read_text()
    body = text.split(f"def {label(b)} : Batch Output := [", 1)[1].split("]", 1)[0]
    for line in body.strip().splitlines():
        flag, state, mass = re.fullmatch(
            r"\(\((true|false),⟨([0-9,]+)⟩\),([0-9]+)\),?", line.strip()).groups()
        assert b != 7 or flag == "false"
        off = 2 if b == 7 else int(flag == "true")
        yield int(mass)*price(off, *map(int, state.split(",")))


def integer_bound(u, data):
    k, coefficient, ticks = {32: (1, 86906880, 13499), 64: (2, 2649600, 111)}[u]
    text = (ROOT/"src"/"Alias29Pooled.lean").read_text()
    pool = int(re.search(rf"if k = {k} then \[([0-9, ]+)\]", text)[1].split(",")[6])
    denominator = 4233566932182983561830534051091732347198977301038435044941933865368420008067072
    atom = 13259844660446897677660399132889935970306396484375 * coefficient
    assert Fraction(atom*pool, denominator) == weight(u, 6)
    unit = 2**192*deck(u, 7, 6)
    factor, rem = divmod(deck(u, 1, 6), deck(u, 7, 6))
    assert not rem and not data[0]
    target = ticks*(denominator*unit)//(10**9*(atom*pool))
    amount = factor*sum(data[7]) + sum(sum(row) for row in data[:7])
    assert amount <= factor*target
    return amount


def generate(u, root, count=32, size=5):
    assert u in (32, 64) and count > 0 and size > 0
    ns = f"{NS}.Wide{u}"
    with redirect_stdout(StringIO()):
        data = [list(read(root, u, b)) for b in range(8)]
    amount = integer_bound(u, data)

    def header(imports):
        return "".join(f"import {m}\n" for m in imports) + f"""
namespace {ns}
open RetainBatch2752 RetainPacked2752.Width{u}Q6
set_option maxHeartbeats 70000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536

"""
    end = f"end {ns}\n"
    bands = []
    for b in range(1, 8):
        rows = data[b]
        dep = [source(u, b), "RetainWideBook62752", "RetainReadScore62752", "RetainWindows2752"]
        fee = f"(price {u} (wideBook {u}).read {str(b == 7).lower()})"
        mods = []
        starts = list(range(0, len(rows), count))
        for i in range(0, len(starts), size):
            mods.append(f"RetainWideSlice{u}_{b}_{starts[i]}_62752")
            s = header(dep)
            for j in starts[i:i+size]:
                chunk = rows[j:j+count]
                s += f"""theorem slice{b}_{j} :
    window {fee} {label(b)} {j} {len(chunk)} = {sum(chunk)} := by
  decide +kernel

"""
            yield mods[-1], s+end
        s = header(mods)
        for j in reversed(starts):
            s += f"""private theorem suffix{b}_{j} :
    value {fee} ({label(b)}.drop {j}) = {sum(rows[j:])} :=
"""
            if j+count >= len(rows):
                s += f"  window_last slice{b}_{j} (by decide +kernel)\n\n"
            else:
                s += f"  window_step slice{b}_{j} suffix{b}_{j+count}\n\n"
        bands.append(f"RetainWideSum{u}_{b}62752")
        yield bands[-1], s + f"""theorem bandSum{b} :
    value {fee} {label(b)} = {sum(rows)} :=
  window_start suffix{b}_0

""" + end
    yield f"RetainWideScore{u}62752", header(bands+[f"RetainWideCombined{u}_662752"]) + f"""theorem score{u} :
    score (wideBook {u}) direct7 checked6 = {amount} := by
  rw [score_read, checked6, bandSum7]
  simp only [append_eq, bandSum1, bandSum2, bandSum3, bandSum4, bandSum5, bandSum6]
  simp only [targets6_0, value, Nat.zero_add]
  decide +kernel

""" + end


if __name__ == "__main__":
    for mod, text in generate(int(sys.argv[1]), ROOT/"src"):
        if len(sys.argv) == 2:
            print(mod)
        elif mod == sys.argv[2]:
            print(text, end="")
            break
