# Native 144-bit bank interface for all Product cells

Specialize the existing CellCommon checker to the generated inputs.
The per-cell proposal only passes twelve PairBanks. This version checks
all supported states. A reachability-only replay does not establish its
premise.

```lean
def tests (q u : Nat) (A : Nat → PairBank) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let full := checkRange 0 (numStates n)
  (List.range 12).all (fun j => full (checkWellFormedAt q S j (A j))) &&
  (List.range 11).all (fun j => full (checkStepAt q u n (rad q u) (row u q)
    S sharedEBank panelOnes panelMask j (A j) (A (j+1)))) &&
  full (checkGuardAt q S (fees q) (A 11))

theorem native_le (q u : Nat) (hq : 6 ≤ q) (A : Nat → PairBank)
    (ok : tests q u A = true) (j : Nat) (hj : j ≤ 11) (s : Mix.State)
    (hs : Supported q j s) (r : Nat) (hr : r ≤ 48) :
    first q u j s r ≤ pageOf q (min q 9) A j s r
```

The cap lies between six and nine, so the supplied inverse state map is
certified by checkRankInvOf_ok. Split the three tests, then apply
receiptOfCellChecks with the two list memberships supplied by j ≤ 11
and j < 11 respectively. Guard and offers match the generated ones by
definition and receiptExactOf. ProductLeast.least applies to any such
bank. At j zero apply hroot_of_lt8, specialize r to 0, 16 and 17 and
apply ProductReadout.readout. Check the numerical proposal at the same
point as the existing checker. In particular it uses one combined clamp
per shift. Sixteen is a lane index, independent of the width tag.

## Numerical replay of the lane checks

Run `python3 -I -B docs/reduction/scripts/ProductNarrow2752.py` from the
repository root. Two optional positional inputs are the scalar and edge
serializations of CandidateProductRows, in that order. The script checks
both digests before using that shortcut. The 45 output lines have SHA256
`32d940aefbfe99d27682156093d9623c9c350d58775f381af4b3ff46116613e4`.

All 40 cells together visit 460,999 rows from the roots and 514,436
after enumeration of the support. The largest step top including
rounding bias takes 142 bits. The largest output takes 74. The packed
monotonicity and step sufficient tests succeed throughout. With 76,578
terminal rows, this covers 48 × (514,436 + 437,858) = 45,710,112 scalar
comparisons in the original two loops. This counts the comparisons
covered, without predicting the kernel time or counting repeated checks
inside a shortcut.

The combined clamp gives root SHA256
`3ea1ad69c778c73831836bb3a448757b13620dc9a9fe759c365f44b10f10078e`.
Early clamping reproduces the [sparse replay](ProductSparse2752.md)
digest. All 317 roots agree in lanes 0 through 20, including every lane
used for the fee and mean. Lane 21 differs at 16 roots. For example,
at q = 6, u = 16, k = 1, lane 27 is two integer units higher under
early clamping. Do not identify the full panels. The combined fee and
mean in μG rounded to nine places are 9445.010844633 and 27802.602123923.

Replacing the 64,911 B helper subtotal in [the size scenario](ProductStatus2752.md)
by 86,411 B gives 2,096,650 B, still 384,810 B over Product alone.
Adding [retained supply](RetainedSupply2752.md) at 845,345 B gives
2,941,995 B, leaving 64,224 B if the two allowances can be pooled.
This is a projection before numerical Lean instantiation and kernel validation.
