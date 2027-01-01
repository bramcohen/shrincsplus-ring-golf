# Combining Front arrivals and verifying menu prices

Retain the full deletion key through the profile maximum. The
following second grouping is by menu **after** all locations of the
deleted donors have been considered. Work in Uniform2752FrontMenu,
import Uniform2752InteriorBandSieveExtraGroup and use its opens.

```lean
abbrev Menu := List (Nat × Nat × Int)
abbrev Row := Menu × Nat
def value (q r i l : Nat) (M : Menu) := (mxOf q r i M).getD l 0
def total (f : Menu → Nat) (L : List Row) :=
  (L.map fun p => p.2 * f p.1).sum
def addRow (x : Row) : List Row → List Row
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (y.1,x.2+y.2) :: ys else y :: addRow x ys

theorem add_total (f : Menu → Nat) (x : Row) (L : List Row) :
    total f (addRow x L) = x.2 * f x.1 + total f L
theorem gather_total (f : Menu → Nat) (L : List Row) :
    total f (L.foldr addRow []) = total f L

def arrivals (caps : List Nat) (i col : Nat) : List Row :=
  (binKeys.filter fun k => k.2.1.length == i && k.2.2.2.1 == col).map fun k =>
    (menuOf caps k, k.2.2.2.2 * k.2.2.1)

theorem extra_gather (q r : Nat) (caps : List Nat) (i h col : Nat) (trim : Menu → Menu)
    (eq : ∀ M, value q r i (h-i) (trim M) = value q r i (h-i) M) :
    extraRef q r caps i h col = if i ≤ h then
      total (value q r i (h-i)) (((arrivals caps i col).map
        (fun x => (trim x.1,x.2))).foldr addRow []) else 0

theorem value_le (q r i l B : Nat) (M : Menu) (hl : l < CUT+1-i) :
    value q r i l M ≤ B ↔
      ∀ x ∈ M, (terms q r i x.1 x.2.1 x.2.2).getD l 0 ≤ B
theorem value_trim (q r i l : Nat) (M N : Menu)
    (sub : ∀ x ∈ N, x ∈ M)
    (cap : ∀ x ∈ M, (terms q r i x.1 x.2.1 x.2.2).getD l 0 ≤ value q r i l N) :
    value q r i l N = value q r i l M
```

Induct on L. A match uses add_mul and associativity. A miss swaps
the first two summands after induction. Apply add_total under foldr
to get gather_total. Rewrite the fold in extra_gather, unfold total
and arrivals and simplify map_map. Split the date guard. If true
use eq on each summand. If false sum the constant zeros. The empty
menu is allowed. The fold is a specification and can operate inside
disjoint routing leaves. Key equality is sufficient for addition.
No completeness of grouping is required.

For value_le use mxOf_getD, the true branch, foldl_max_le, zero_le
and mem_map. For value_trim outside the valid interval both values
are zero by mxOf_getD. Otherwise use value_le twice, once with cap
and once restricting the reflexive bound on M to N. For a failed
certificate set trim M = M. The winning item can vary by coordinate
and rate. There is no premise that one witness wins everywhere.

## Measured menu reduction

[FrontMenu2752.py](scripts/FrontMenu2752.py) rebuilds q=29 menus.
For each menu choose the first item covering the largest number of
still uncovered positive maxima over all 20 rates and coordinates.
Repeat until all are covered, and recheck every maximum. Across
2,938 menus with 7,949 nonzero column weights, 9,646 item occurrences
become 5,785. There are 1,836 different trimmed keys, compared with
1,794 distinct price vectors including the erasure count. The three
output lines have SHA-256
`8b87ce70e8790e7efca62aee08f3ce7833d24e0bd95b8baba125a847eecc3923`.
Checking discarded items still costs work. This gives no timing credit.

## Full retained comparison

Run [FrontPrices2752.py](scripts/FrontPrices2752.py) with the src
directory from 2a54a2d0dd4690a810aca9b38fa59d1732b3fbcc. The inputs
are Uniform2752RetainedDated and Uniform2752RetainedArithmetic, git
blobs ecc92b30f69890b9b7c914159e8e7c34a2bbc2da and
1a741881290d1a9ffb79e9981bbeb0176de3e150. Extract the maximum
16-bit dated slot on the next two or nine dates and round up by 32.
Regenerate upper at first index 5−j truncated at zero. Compare all
seven coordinates with the 225-bit slots, padding triples with zero.

All 4,284 entries agreed across 612 cases, including 288 triples
and 324 ordinary cases at the 20 rates. The 15,582 profile groups
produced the 2,938 menus. The three output lines have SHA-256
`47386da89aac4523fee15466be8777396d428fcc283aa6ff227813cfe2599cb0`.
Numerical delta 0 μG. Proving the finite comparisons and the dated
lookup dispatch in Lean remains separate from the identities above.
