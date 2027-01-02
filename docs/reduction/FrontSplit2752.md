# Minimum shared splits for the two Front checks

A retained row entry has a target B and eight heights h. At fixed
rate, first and z, let M h be the sum of the rounded main columns
7f+z over f ≥ first. Let E h be the corresponding extra sum. Keep
all ceilings inside these definitions. The requirement is exactly
M h + E h ≤ B for every h. Replacing this by max M + max E ≤ B
fails on 306 of the 420 entries.

## Separating the two computations

Each height admits the integer interval [M h, B−E h] if E h ≤ B.
A single natural x in this interval allows two independent kernels
to check M h ≤ x and x + E h ≤ B. The latter form handles truncated
subtraction safely, including B=0. Assign several heights the same
split whenever their intervals overlap at that point. Certificates
are lists of (eight-bit mask, split) pairs. Overlap between masks
is harmless if both checks use exactly the same mask data.

```lean
abbrev Splits := List (Nat × Nat)
def covers (L : Splits) :=
  (List.range 8).all fun h => L.any fun p => p.1.testBit h
def testSide (L : Splits) (P : Nat → Nat → Bool) :=
  L.all fun p => (List.range 8).all fun h => !(p.1.testBit h) || P h p.2

theorem split_ok (M E : Nat → Nat) (B : Nat) (L : Splits)
    (cover : covers L = true)
    (left : testSide L (fun h x => decide (M h ≤ x)) = true)
    (right : testSide L (fun h x => decide (x + E h ≤ B)) = true) :
    ((List.range 8).map fun h => M h + E h).foldl max 0 ≤ B
```

Use foldl_max_le from Uniform2752InteriorBandSieveExtraGroup.
Invert membership of map. For that h, List.all_eq_true and
List.any_eq_true give one pair p with testBit true. Specialize
both universal checks to p and h. Simplify the bit and the two
decisions, then apply Nat.add_le_add_right and transitivity.
This proves sufficiency for any supplied certificate.

In a new namespace open Uniform2752InteriorBandSieveUpperRef.
The following links the test directly to the sieve.

```lean
def suffix (first z : Nat) (H : Nat → Nat → Nat) (h : Nat) :=
  ((List.range 3).map fun f => if first ≤ f then H h (7*f+z) else 0).sum

theorem split_sieve (q r first z B : Nat) (K : Nat → Nat) (M E : Nat → Nat)
    (hf : first < 3) (hz : z < 7)
    (fee : ∀ h < 8, suffix first z (HRef q r (capsOf q K)) h ≤ M h + E h)
    (bound : ((List.range 8).map fun h => M h + E h).foldl max 0 ≤ B) :
    ((sieveRef q r K).getD first []).getD z 0 ≤ B
```

Unfold sieveRef and simplify both getD map lookups with hf and hz.
Apply foldl_max_le in both directions, using fee on each element
of range 8 and CUT=7. Supply fee by distributing the sum of HRef,
using main_total from [FrontTotal](FrontTotal2752.md) and the
per-column extra_sum_le or [FrontMenu](FrontMenu2752.md). These
are still separate numerical obligations. The split makes it
unnecessary to retain the full main words between the two checks.

## Optimality and data

Among uncovered intervals choose the least upper endpoint x and
cover every remaining interval containing x. All unchosen intervals
start strictly above x because none ends below x. Thus the successive
pivot intervals are pairwise disjoint. Each needs a distinct point,
and the greedy algorithm uses exactly this many. This proves
minimality of the number of shared splits for the given M,E,B.

Run [FrontSplit2752.py](scripts/FrontSplit2752.py) with src at
3ebc9588313a461fe839d02c28a575bafeb3e74a. Using mainTab, litE and
rowL, all 420 maxima matched. The numbers requiring one through four
splits were 114, 239, 64 and 3. All 796 splits fit in 212 bits each.
With eight mask bits per split this is 43,780 hex digits before row
lengths, declarations and proofs. No split adds μG. This replaces
the payload estimate for [FrontTotal](FrontTotal2752.md) when used
together. It does not remove its computations. The three summary
lines have SHA-256
`965df1a7366beb841084d2055f6f5d9d7cf3b7e6fd30a981423d286112e9676d`.
