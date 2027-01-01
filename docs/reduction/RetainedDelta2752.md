# Check the retained difference at the point of use

Work on the retained suppliers of [RetainedSupply](RetainedSupply2752.md)
using the original consumer at 1db8df402. In Retained.Recorded in
Uniform2752RetainedConcrete, immediately after Certified, use

```lean
def Delta (e j : ℕ) (b : Bool) :=
  (rates e j b).Valid ∧
  (rates e j b).sharedQuote j true e ≤ Compact.units e j b (budget j) +
    if e = 1 then 0 else (rates e j b).sharedQuote j false (past (fourth 1 29) e)

theorem ofDelta {e j : ℕ} {b : Bool} (h : Delta e j b) : Certified e j b := by
  refine ⟨h.1, ?_⟩
  rw [← Raw.sharedQuote_eq, ← Raw.sharedQuote_eq]
  exact h.2

theorem certificate1_0_0 : Certified 1 0 false := by
  apply ofDelta
  unfold Delta Raw.Valid
  decide +kernel
```

The upper is the forward price at e. The lower is evaluated at
the actual predecessor, with the zero exception at endpoint one.
The two sharedQuote_eq rewrites identify the two sides with those
in Certified. This checks a natural inequality without truncated
subtraction or an assumed ordering of the two charges. In particular
a negative signed difference is still allowed. The valid conjunct
retains all block, fee and initial front bounds.

Use one independent kernel test for each of the 612 supported triples.
There are nine endpoints and 36 dates, with one flag for dates
0 through 3 and two flags thereafter. Keep the original names,
bucket proofs, all and budget_bound. Remove only from_checked and
the 1,224 intermediate upper and lower numeral equalities from the
linked branch. At the reference snapshot only these certificates
use those equalities. The old standalone table remains available
on its original branch for clients needing the exact numerals.

The arithmetic checks now run together within one case. Recheck
memory, heartbeat and kernel time before integration. No cost or
probability parameters change. If a consumer needs old equalities
or the merged checks are too costly, restore the old split route
and its allocation. Compare only against the already reduced
arithmetic supplier, never the full original literals.
