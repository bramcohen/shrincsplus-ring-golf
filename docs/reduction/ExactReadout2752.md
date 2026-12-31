# One exact certificate for each chosen column

In Uniform2752ColumnsTBoundsCells at f31bae9eb, in the namespace
Uniform2754.ChainDetailed.Product.Columns and with the opens of
Readout, use the following type and theorem.

```lean
def ExactReadout (k : Fin 3) (i : Fin 28) : Prop :=
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      productL k i j 0) = (tgt33 k i).1 ∧
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 2) =
        (tgt33 k i).2.1 ∧
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 0) =
        (tgt33 k i).2.2 ∧
  productL k i ⟨0, Nat.zero_lt_succ _⟩ 0 ≠ 0

theorem ExactReadout.bound {k : Fin 3} {i : Fin 28} (h : ExactReadout k i) :
    Readout k i (tgt33 k i)
```

The first three projections give equality with the targets for the
mean, the weighted value at two and the fee at zero respectively.
Apply le_of_eq to each of h.1, h.2.1 and h.2.2.1 in that order.
The last projection witnesses the nonzero lane independently of the
three bounds. For arbitrary rationals, three comparisons
0 ≤ 0 with a separate lane value zero do not establish that this
lane is nonzero. This example concerns the projection rule alone.
Keep the exact checks including the last projection.

Use exactly the cells in chosen, namely k = 0 and i from 8 to 26
inclusive, or k = 1 and i from 11 to 24 inclusive. There are
19 + 14 = 33 cases. For each keep readoutEq_k_i as a kernel
decision after unfolding ExactReadout, and obtain readout_k_i
by applying ExactReadout.bound. At the given index the size
i.val+1 reduces to the original literal and the two proofs that
zero fits the lane type agree by proof irrelevance. Thus the
original propositions are preserved by definitional equality.
Leave readout, tbounds_of_rootCostV and the security wrapper intact.
In particular the root comparison remains an input.

The original allocation is 31,438 B. Charge the complete new file
including axiom checks against that allocation, irrespective of the
larger original raw size. Measure kernel effects separately.
