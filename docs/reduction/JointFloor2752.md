# Least product required by a fixed trace

Use the notation of JointScalar. Define cells q u as the product of
powersetCard of the initial size and all Offsets. Put massAt S c u x =
normalized k (pairDraw S.family c u x). For each cell divide this mass by
allowance k q u g x.2. Define floorPrice S c u g as the maximum of the
ratios and zero (including zero even when there are no cells).
DarkOK S c u g says every cell with zero allowance has mass at most zero.

```lean
theorem floor_iff (hg : ∀ f, 0 ≤ g f) (p : ℚ) (hp : 0 ≤ p) :
    (∀ x ∈ cells q u, massAt S c u x ≤ allowance k q u g x.2 * p) ↔
      DarkOK S c u g ∧ floorPrice S c u g ≤ p

theorem quoteFloor (hg : ∀ f, 0 ≤ g f) :
    (∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)), Nonempty (Quoted S c u g w B)) ↔
      (∀ i, 0 ≤ rowPrice k q u g w i) ∧ DarkOK S c u g ∧
        floorPrice S c u g ≤ ∏ i, rowPrice k q u g w i
```

Apply the max universal property. At positive allowance transpose by
div_le_iff₀. At zero allowance the ratio is zero by total division, so
retain the separate test. For instance mass one, allowance zero and price
zero passes a ratio-only test and fails the required inequality. Apply the
first equivalence at the product of the nonnegative row prices to obtain
the second via scalar_iff. This maximum is a logical specification only,
since enumerating all buckets and tickets is impractical.

A simultaneous bound U on the old prices can serve as the new weights
when supported by physical witnesses. In the opposite direction every
nonnegative weight w' ≤ w on a reached row inherits its PhysicalDate,
provided the mark is unchanged. For inactive rows both bounds force
zero, and in each active constructor just compose the upper inequalities.
Thus price tests can be separated from physical feasibility without
assuming a monotonicity property of ticket selection.
