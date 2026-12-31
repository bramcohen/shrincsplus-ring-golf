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
