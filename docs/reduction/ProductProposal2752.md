# Backward Product proposal with separate checks by layer

Use the bank constructors in CellCommon, with all four quota slots
enabled at stage three. The proposal is untrusted. Each layer can use
the existing range join for independent intervals. First define the
following in the Generated namespace. Use the same arguments for
packedFast as checkStepFast, replacing its final list check by
`enough ap.2 tp || step ap.2 tp`.

```lean
theorem packedFast_eq : packedFast = checkStepFast

def back (q u : Nat) : Nat → PairBank
  | 0 => buildGuardBank q (min q 9) (stateByRankOf (min q 9)) (fees q)
      padLoOnes padHiOnes
  | d+1 => buildStepBankFast q u (min q 9) 15 (rad q u) (row u q)
      (stateByRankOf (min q 9)) sharedEBank panelOnes panelMask outPanelMask
      round68 padLoOnes padHiOnes (10-d) (back q u d)

def proposal (q u j : Nat) := back q u (11-j)

def layer (q u : Nat) (A : Nat → PairBank) (j : Nat) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let C := buildContractBank q u n 15 j S sharedEBank panelOnes panelMask (A (j+1))
  checkRange 0 (3 * numStates n) (checkContractMeta q u n j S sharedEBank) &&
  checkRange 0 (numStates n) (packedFast q u n 15 (rad q u) (row u q)
    S panelOnes j C (A j))

def validate (q u : Nat) (A : Nat → PairBank) : Bool :=
  let n := min q 9
  let S := stateByRankOf n
  let full := checkRange 0 (numStates n)
  (List.range 12).all (fun j => full (quickWell q S j (A j))) &&
  (List.range 11).all (layer q u A) &&
  full (checkGuardAt q S (fees q) (A 11))

theorem validated (q u : Nat) (hq : 6 ≤ q) (A : Nat → PairBank)
    (ok : validate q u A = true) : tests q u A = true
```

At depth d+1 the stage is 10−d and the successor has depth d
for 0 ≤ d ≤ 10. No property of the recursion is required for soundness.
Rewrite packedFast by step_eq under function extensionality. Split the
three validation conjuncts and use well_exact on the first. For each
interior stage split layer into metadata and arithmetic. The contraction
bank equality required in checkStepFast_to_checkStep holds by definition.
Supply the inverse rank test with checkRankInvOf_ok since 6 ≤ min q 9 ≤ 9.
This yields the middle conjunct of tests. The last is unchanged.
Apply native_bounds with A = proposal q u after validation. This gives
the existing three readout inequalities. Neither success of the Boolean
on those forty proposals nor a resource bound follows from this theorem.

## Metadata enumeration

Run `python3 -I -B docs/reduction/scripts/ProductProposal2752.py`.
Optionally pass the pinned edge serialization as the only argument.
The 41 lines have SHA256
`e1a5e363fd686defc9738756faad02b8d86ca501372b6f332a88e1f556e9720a`.

Across all 440 step layers, 437,858 supported rows give 5,218,255
terms but only 977,141 distinct contraction lookups when shared within
each layer. Each term has an active core and shift. All indices fit since
the entire state count times three roles times the shift multiplicity
fits the bank depth, using the existing inverse rank test. The check
also ranges over unused active cores. For 982,150 active cores before
shift expansion, all 10,982,006 edge occurrences satisfy successor
support and the shift limit. These totals count repeated cells even
when computation was cached.

The term enumeration can set all discarded radii to zero because those
entries affect only the separate payment. For this enumeration only,
replace x and y by x+y and zero inside offers. Its term calculation
uses x and y only through their sum. The core lookup and successor test
still use the original ordered pair. This tests the finite metadata
conditions independently of the packed value checks in ProductNative.
