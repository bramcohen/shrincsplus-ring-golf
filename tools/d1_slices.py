"""Generate per-count kernel certificates for the packed D1 fold."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from d1_fourth_rows import ceildiv, masses, words
from d1_mask_routes import dictionaries, outputs
from d1_rank_columns import NAMESPACE
from d1_rank_prices import quotes
from d1_single_moments import height_bank, module as single_module

DICT = list(dictionaries())
W, B = 704, 384
MASK = (1 << W) - 1


@cache
def prices(block):
    return {int(s[:8], 16): int(s[8:], 16) for s in quotes(block)}


@cache
def route(phase, a, h, test, k):
    """Group mask moves by field offset and multiplicity."""
    dest = k if test == 'old' else h + (test == 'join')
    targets = DICT[phase + 1][dest]
    bins = defaultdict(int)
    for i, src in enumerate(DICT[phase][a]):
        for m, weight in Counter(outputs(src, phase, test, k, h)).items():
            bins[targets.index(m) - i, weight] |= MASK << i * W
    return dest, tuple((max(0, -d) * W, max(0, d) * W, m, wt)
                       for (d, wt), m in bins.items())


@cache
def rates(t, last, a, test, k):
    """Reverse rank prices for the closing dot product and flag unknown fields."""
    phase = t % 4
    fail = 1 << phase if last else 0
    price = prices(min(2, t // 4))
    result = missing = 0
    for idx, src in enumerate(DICT[phase][a]):
        active, retired = next(outputs(src, phase, test, k, a))
        ms = sorted(active + retired)
        key = fail + sum(x << (4*i + 4) for i, x in enumerate(ms))
        if ms and key not in price:
            missing |= MASK << idx * W
        amount = price.get(key, 0) if ms else 1 << 48
        result = (result << W) + amount
    return (result, missing)


@cache
def point(u, t, d, virgin):
    n = 1 << t
    hits = (n * u + 2048) // 2049 - n // 2049 if d < n * u else 0
    later = {2049: 1 << 37, 1024: 1 << 38, 1023: 1 << 39}[d]
    return max(ceildiv(hits << 48, (u - 1) * n), 0 if virgin or t < 9 else later)


def moves(u, q, last, start, t, k, c, p, flags, g, i):
    """Enumerate uniformMoves for a reset scalar state and survivor count i."""
    age = t if t < start else t - start
    block = last // 4 * 4
    rebate = t + 8 >= last and not (flags & (1 << ((t+12-block)//4)))
    slots = (max(0, c - k - 2 * p), q - c)
    stale = q if g == 7 else 2 * g

    def total(fresh, date, d, n):
        a = min(stale, n) if fresh else n
        return a * point(u, date, d, fresh and t < start) + (n - a) * point(u, date, d, True)

    for mode in range(3 if p else 1):
        serve = p and mode == 0
        j = i + (mode == 2)
        z = ((3 if rebate else 12) if serve else 1 if rebate else 3) if p else 4
        if t == last or serve or k:
            test = 'old' if t == last or (not serve and i == k) else 'skip'
            yield (j, 0, 0, p, test, z, k + 2, False)
        if t == last:
            continue
        for a, n in enumerate(slots):
            if n <= 0:
                continue
            if a or age >= 9:
                far, near = (total(a, t, d, n) for d in (1024, 2049))
                yield (j, 0, a, p, 'skip', z * (far + near), k + 51, True)
                yield (j, 0, a, True, 'leave', z * far, k + 50 + int(rebate and (not p)), True)
                yield (j + 1, 0, a, p, 'join', z * near, k + 51, True)
            if i == k and (a or age >= 8):
                for b, m in enumerate(slots):
                    rest = m - (a == b)
                    if rest > 0 and (b or age >= 8):
                        fee = total(a, t + 1, 1024, n) * total(b, t + 1, 1023, rest)
                        yield (j, 1, a + b, p, 'skip', z * fee, k + 98, True)


def compute(u, q, last, initial, seeds, indices):
    """Replay one initial count, or all counts together when initial is None."""
    block = last // 4 * 4
    start = max(0, block - (12 if last % 4 < 2 else 8))
    # Keys carry center, count, pending mode, flags, group and active length.
    counts = range(q+1) if initial is None else (initial,)
    rows = {(i, c, 0, 0, 0 if start else 7, 0): x
            for c in counts for i, x in enumerate(seeds[c]) if x and i in indices}
    for t in range(4, last + 1):
        phase = t % 4
        close = phase == 3 or t == last
        shift = 176 if close else 128
        out, weights = (Counter(), Counter())
        for (k, c, p, flags, g, a), x in rows.items():
            if t == start:
                busy = k + 2 * p
                g, c = (7, busy)
            n = len(DICT[phase][a])
            assert a <= k <= 30 and 0 < x < 1 << W * n
            assert all((x >> W * i & MASK < 1 << B for i in range(n)))

            def routed(h, test):
                if test == 'old' and k > 3:
                    test = 'skip'
                key = k if test == 'old' else 4
                if close:
                    amt, missing = rates(t, t == last, a, test, key)
                    assert not x & missing, (t, a, test, key)
                    return (0, x * amt >> (n - 1) * W & MASK)
                dest, bins = route(phase, a, h, test, key)
                return (dest, sum((((x & m) >> down << up) * wt for down, up, m, wt in bins)))

            cache_row = {}
            for h in ([a] if close else range(a + 1)):
                base = k if close else k - a
                for j in ([k] if t == last else range(base + 1)):
                    i = j if close else j + h
                    choices = moves(u, q, last, start, t, k, c, p, flags, g, i)
                    for new, wait, add, extra, test, z, d, fresh in choices:
                        if not z:
                            continue
                        if (h, test) not in cache_row:
                            cache_row[h, test] = routed(h, test)
                        active, word = cache_row[h, test]
                        if not word:
                            continue
                        flag = flags
                        if t >= start and (extra or (t >= block and (k or fresh))):
                            flag |= 1 << ((t + 12 - block) // 4)
                        dest = (new, c + add, wait, flag, g, active)
                        factor = comb(base, j) * z << (128 - d)
                        out[dest] += factor * word
                        weights[dest] += factor * word if close else factor
        # Round once after all contributions to each destination have arrived.
        rows = {}
        for dest, v in out.items():
            n = len(DICT[0 if close else phase + 1][dest[-1]])
            assert weights[dest] * (2 if close else 1 << (B + 12)) + (1 << shift) - 1 < 1 << W
            rows[dest] = sum((ceildiv(v >> W * i & MASK, 1 << shift) << W * i for i in range(n)))
    counts = Counter()
    for (k, c, p, flags, g, a), x in rows.items():
        high = int(bool(flags & 8 or k)) + (flags & 6).bit_count()
        counts[c, min(c, high)] += x
    assert sum(counts.values()) < 1 << 384
    return counts


def packet(counts):
    word = sum((x << 384 * (4 * c + h) for (c, h), x in counts.items()))
    if not word:
        return '0'
    low = (word & -word).bit_length() - 1
    return f'(0x{word >> low:x} <<< {low})'


def declarations(u, q, last, lo, hi, counts):
    lines = [f"""import Uniform2754IncompleteD1PackedSlice
namespace {NAMESPACE}
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2000000
"""]
    for c in range(lo, hi):
        key = f"slice{u}_{q}_{last}_{c}"
        lines.append(f"""def {key} : Nat := {packet(counts[c])}
theorem {key}_ok : sliceOK ⟨{u},{q},{last}⟩ {W} {B} {c} {key} = true := by decide +kernel
#print axioms {key}_ok
""")
    lines.append(f"end {NAMESPACE}\n")
    return "\n".join(lines)


def groups(q, c):
    """Keep each kernel reduction small, including the zero tail above c."""
    boundaries = [0] + [i for i in (9, 15, 19, 23, 26) if i <= c] + [q+1]
    return [list(range(a, b)) for a, b in zip(boundaries, boundaries[1:])]


def parts_module(u, q, last, lo, hi, chunks):
    lines = [f"""import Uniform2754IncompleteD1PackedPartsCheck
namespace {NAMESPACE}
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2000000
"""]
    for c in range(lo, hi):
        key = f"slice{u}_{q}_{last}_{c}"
        parts = []
        for j, (indices, counts) in enumerate(chunks[c]):
            name = f"{key}_part{j}"
            parts.append(name)
            lines.append(f"""def {name} : SlicePart := ({indices},{packet(counts)})
theorem {name}_ok : partOK ⟨{u},{q},{last}⟩ {W} {B} {c} {name} = true := by decide +kernel
""")
        lines.append(f"""def {key} : List SlicePart := [{','.join(parts)}]
theorem {key}_ok : partsOK ⟨{u},{q},{last}⟩ {W} {B} {c} {key} = true := by
  rw [partsOK,Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  unfold {key}""")
        for part in parts:
            lines.append(f"  rw [List.all_cons,Bool.and_eq_true]\n  refine ⟨{part}_ok, ?_⟩")
        lines.append(f"  rfl\n#print axioms {key}_ok\n")
    lines.append(f"end {NAMESPACE}\n")
    return "\n".join(lines)


def bank(u, q, last, names, counts):
    if u == 64:
        kind, default, test, price = "List SlicePart", "[]", "partsOK", "partsPrice"
    else:
        kind, default, test, price = "Nat", "0", "sliceOK", "slicedPrice"
    tag = f"{u}_{q}_{last}"
    data = f"sliceData{tag}"
    imports = "\n".join(f"import {name}" for name in names)
    cases = "\n".join(f"  | {c} => slice{tag}_{c}" for c in range(q+1))
    checks = "\n".join(f"  · exact slice{tag}_{c}_ok" for c in range(q+1))
    total = sum(counts, Counter())
    assert all(h == 1 and 0 < c <= q for c, h in total)
    amounts = [ceildiv(total[c, 1], factorial(q)) for c in range(q+1)]
    assert max(amounts) < 1 << 272
    prices = sum(x << (272*c) for c, x in enumerate(amounts))
    return prices, f"""{imports}
import Uniform2754IncompleteD1SingleProfile

namespace {NAMESPACE}
open _root_.Uniform2754.D1.Fresh (singleCap)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 2000000

def {data} : Nat → {kind}
{cases}
  | _ => {default}

theorem slices{tag} (c : Nat) (hc : c ≤ {q}) :
    {test} ⟨{u},{q},{last}⟩ {W} {B} c ({data} c) = true := by
  interval_cases c
{checks}

def slicePrices{tag} : Nat := 0x{prices:x}

theorem priceTable{tag} : ∀ c : Fin {q+1}, ∀ h : Fin 4,
    {price} ⟨{u},{q},{last}⟩ {data} (c.val,h.val) =
      singleCap slicePrices{tag} (c.val,h.val) := by decide +kernel

#print axioms slices{tag}
#print axioms priceTable{tag}
end {NAMESPACE}
"""


def modules(out, u):
    q, last, batch = 28, 6, 4
    seeds = list(masses(u, q, list(words())))
    chunks = []
    for c in range(q+1):
        partition = groups(q, c) if u == 64 else [range(q+1)]
        chunks.append([(part, compute(u, q, last, c, seeds, part)) for part in partition])
    counts = [sum((cost for _, cost in chunk), Counter()) for chunk in chunks]
    names = []
    out.mkdir(parents=True, exist_ok=True)
    for lo in range(0, q+1, batch):
        name = f"Slice{u}_{q}_{last}_{lo}"
        hi = min(q+1, lo+batch)
        if u == 64:
            source = parts_module(u, q, last, lo, hi, chunks)
        else:
            source = declarations(u, q, last, lo, hi, counts)
        (out / f"{name}.lean").write_text(source, encoding="utf-8")
        names.append(name)
        print(name)
    name = f"Slice{u}_{q}_{last}Bank"
    prices, source = bank(u, q, last, names, counts)
    (out / f"{name}.lean").write_text(source, encoding="utf-8")
    print(name)
    name = f"Slice{u}_{q}_{last}Moments"
    source = single_module((16, 32, 64).index(u), range(4, q+1), last, prices)
    (out / f"{name}.lean").write_text(source, encoding="utf-8")
    print(name)


def bridges(out):
    generated = "tools/d1_slices.py OUT all"

    def write(name, text):
        (out / f"{name}.lean").write_text(text, encoding="utf-8")
        print(name)

    widths = (16, 32, 64)
    imports = "\n".join(f"import Slice{u}_28_6Bank" for u in widths)
    write("SliceSixthTable", f"""{imports}
namespace {NAMESPACE}
def sixthData (u : ℕ) :=
  if u = 16 then slicePrices16_28_6 else if u = 32 then slicePrices32_28_6 else slicePrices64_28_6
end {NAMESPACE}
""")
    write("SliceSixthBank", height_bank(6, "sixth", "SliceSixthTable",
                                        lambda u: f"Slice{u}_28_6Moments", generated))
    cases = []
    for width in widths:
        theorem = "partsSingle" if width == 64 else "slicedSingle"
        tag = f"{width}_28_6"
        cases.append(f"""  · exact {theorem} (r := ⟨{width},28,6⟩) rfl (by decide) (by decide) (by decide)
      sliceData{tag} slices{tag} priceTable{tag} le z hz""")
    body = "\n".join(cases)
    write("SliceSixthAnchor", f"""import SliceSixthTable
import Uniform2754IncompleteD1SliceSingle
import Uniform2754IncompleteD1PartsAnchor

namespace {NAMESPACE}
open _root_.Uniform2754.D1.Fresh (singleCap classPairs)
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem sixthPrices {{u q : ℕ}} (hu : u = 16 ∨ u = 32 ∨ u = 64) (le : q ≤ 28)
    (z : ℕ × ℕ) (hz : z ∈ classPairs q) :
    anchorCost rankPrice ⟨u,28,6⟩ z ≤ (singleCap (sixthData u) z : ℚ) / 2^256 := by
  rcases hu with rfl|rfl|rfl
{body}

#print axioms sixthPrices
end {NAMESPACE}
""")
    write("SliceSixthBounds", single_bounds("sixth", 6))


def single_bounds(title, last):
    return f"""import Slice{title.title()}Bank
import Slice{title.title()}Anchor
import Uniform2754IncompleteD1EmptyCases

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly.Stem.D1
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

theorem {title}Plan : ∀ k : Fin 3, plan {last} k = [] := by decide +kernel

def {title}CellsCost (i : Fin 28) (k : Fin 3) :=
  upperTable (16*2^k.val) (i.val+1) (singleCap ({title}Data (16*2^k.val)))

theorem {title}Bounds (i : Fin 28) (k : Fin 3) (h : 4 ≤ i.val+1)
    (profile : ℕ × ℕ → ℕ) (hp : ∀ c, profile (c,1) = singleProfile (i.val+1) 768 c) :
    (1 + ∑ z ∈ classPairs (i.val+1), {title}CellsCost i k z) * 9^(i.val+1) < 2^768 ∧
    ∀ d ≤ i.val+1, (d.factorial : ℚ) * digit 768 d
      (∑ z ∈ classPairs (i.val+1), {title}CellsCost i k z * profile z) *
      (degreeScale k.val {last+1} / 2048)^d *
      (Load.commonPrice k i * (Load.unitCap k * 2) * 10^6 * 2^192) ≤
        (digit 352 (i.val+1-d) ({title}Word i k) : ℚ) * upperScale (16*2^k.val) (i.val+1) := by
  have ht : 0 < 2048*(16*2^k.val-1) := by fin_cases k <;> decide
  have rate : degreeScale k.val {last+1} = degreeScale k.val 2 := by
    unfold degreeScale
    rw [max_eq_right (by decide : {last+1} ≤ (11:ℕ)),max_eq_right (by decide : 2 ≤ (11:ℕ))]
  rw [rate]
  exact singleSound (by omega : i.val+1 ≤ 28) ht (ampDenPos k) (shortRateExact k) (ampPooled i k)
    profile hp ({title}Bank i k h)

#print axioms {title}Plan
#print axioms {title}Bounds
end Uniform2754.D1.Fresh
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("width", choices=("16", "32", "64", "all"))
    args = parser.parse_args()
    if args.width == "all":
        for width in (16, 32, 64):
            modules(args.out, width)
        bridges(args.out)
    else:
        modules(args.out, int(args.width))
