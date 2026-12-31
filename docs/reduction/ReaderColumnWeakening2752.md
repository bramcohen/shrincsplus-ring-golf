# One exact check for each of the 33 column readouts

Section 1.6.3 at bd854d335, Uniform2752ColumnsTBoundsCells at
cae8a714ff. Keep the exact nonzero diagnostics and all 99
inequalities. Avoid the second large kernel decision at each
cell by using the first proof. This concerns the consumer of
the Product data, outside the Step generators.

## Statement and proof

In Uniform2754.ChainDetailed.Product.Columns define

    ExactR (k : Fin 3) (i : Fin 28) : Prop

by copying the right side of Readout with t replaced by
(tgt33 k i), changing the three weak comparisons to equalities
and conjoining the final clause on the right

    productL k i ⟨0, Nat.zero_lt_succ _⟩ 0 ≠ 0.

Use a transparent definition and leave Readout itself unchanged.
The one additional theorem has type

    weakenR {k : Fin 3} {i : Fin 28} :
      ExactR k i → Readout k i (tgt33 k i).

For h on the left, its first projection is equality of the
weighted zero sum to the first target. Applying Eq.le gives
the first inequality. Apply Eq.le to h.2.1 and h.2.2.1 for the
two weighted Phi sums. Pair these inequalities in the original
order. The final projection h.2.2.2 still witnesses nonvanishing.
This proof uses no order assumptions on the weights or on Phi.

In each readoutEq declaration use ExactR on the same two Fin
literals and unfold it before the existing decision. In each
readout declaration at the same cell use weakenR on that exact
theorem. Keep readout's case distinction and all prints.
The literal Fin bounds reduce definitionally. The proof fields
of the indices are irrelevant. In particular zero is available
because the sum has length i.val+1 even when i.val is zero.

I checked the source clauses at all 19 cells with k=0 and
i=8…26 and all 14 with k=1 and i=11…24. Normalize Fin n and
the width argument n of wRoot with n=i+1 to i.val+1, replace
the Fin literals by k,i, the final zero index by the common
zero witness, and tgt33 k i by t. Splitting at whitespace
gave exactly the equality version of Readout followed by the
nonzero clause for every cell. No decision on a different
expression is required.

## Price

| Scope | Direction | Δ μG | Δ CPU s | Δ B | Risk |
|---|---|---:|---:|---:|---|
| S 1.6.3 | buy space | 0 | 0 | −16000 | low |

From the first non-vacuity comment up to the generic readout
theorem there are 36305 B and 66 kernel decisions. The two
declarations per cell with compact Fin literals, explicit old
Readout type, unfold and decision for ExactR, and weakenR
application total 8205 B. Allow 1600 B for ExactR and weakenR
and 10500 B for overlap and formatting. That reserve covers
5709 spaces in the original block plus the repeated comments
and the short-name allowance on these declarations. Keep the
unchanged file launch. There are 33 fewer decisions, but no
separate timing sample here. Measure before counting a CPU gain.
Do not combine with a replacement eliminating these same 33
checks or the whole module.
