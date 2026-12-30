"""Compare avoidance sums with direct unions for the 65 terminal counts."""
import argparse
from collections import Counter
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWords as words


def signed():
    bits = int(re.search(r"^def guard : Nat := 0x([0-9a-f]+)$", words.alphabet(), re.M)[1], 16)
    ranks = Counter()
    for _ in range(255):
        bits, w = divmod(bits, 65536)
        ranks[w % 16, w // 16 % 16, w // 256] += 1
    assert bits == 0
    center = list(words.columns(0, ranks))
    offsets = (512, 513, 1024, 1025, 1536, 1537)
    outer = [p for d in offsets for p in words.columns(d, ranks)]
    terms = Counter()
    for target, n in center:
        def counts(helpers):
            hits = Counter()
            for y, weight in helpers:
                hits[words.mask(y, target)] += weight
            return [sum(x for key, x in hits.items() if not key & d) for d in range(16)]
        inner, off = counts(center), counts(outer)
        assert (inner[0], off[0]) == (1020, 6120)
        for d, pair in enumerate(zip(inner, off, strict=True)):
            terms[pair] += n * (-1)**d.bit_count()
    return [[sum(sign * a**c * b**h for (a, b), sign in terms.items())
             for h in range(5)] for c in range(13)]


def emit(rows):
    print("def cached (c h : ℕ) : ℕ :=")
    for c, row in enumerate(rows):
        expr = "".join(f"if h = {h} then {v} else " for h, v in enumerate(row))
        print(f"  if c = {c} then ({expr}0) else")
    print("  0\n")
    for c in range(13):
        print(f"theorem group{c} : ∀ h : Fin 5,")
        print(f"    FastPairs.evaluate (FastPairs.mono {c} h.val) 165 = (cached {c} h.val : ℤ) := by")
        print("  decide +kernel\n")
    print("theorem cached_eq (c h : ℕ) (hc : c < 13) (hh : h < 5) :")
    print("    guardCounts c h = cached c h := by")
    print("  have e : FastPairs.evaluate (FastPairs.mono c h) 165 = (cached c h : ℤ) := by")
    print("    interval_cases c")
    for c in range(13):
        print(f"    · exact group{c} ⟨h,hh⟩")
    print("  rw [← count_eq] at e")
    print("  exact_mod_cast e")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = signed()
    assert rows == words.union_counts()
    if args.lean:
        emit(rows)
    else:
        print("65 counts matched, largest", max(map(max, rows)))


if __name__ == "__main__":
    main()
