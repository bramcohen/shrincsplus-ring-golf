# Exact call rows for the ordinary-history tariff

This is a follow-up RP-1 candidate found while measuring the
first Rim and Repair adapters. It isolates a second source of
duplicated accounting inside the retained Rim path. The existing
functions and theorem statements remain the compatibility
boundary.

The common state is `(fuel,height,due)`. It carries a
continuation over the output type. A row contains its allowed
draw indices, the lower height after a split, and four output
operations:

* the empty output for a stop;
* prepend a single draw result to a recursive output;
* the output when a split is terminal;
* prepend the split result to a recursive output.

Keep the last two operations separate. For charts, the terminal
result has a domain `Fin m`, while prepending to the vacant
chart has a domain `Fin m ⊕ Empty`. They are equivalent as
collections but the current continuations take the chart
itself, and an equivalence does not give equality for an
arbitrary continuation. Also keep the single draw operation
separate from a split of multiplicity one, since the physical
one uses `Unit` and the other uses `Fin 1`.

## Common evaluation and comparison

Stop at fuel zero, due zero, a stop rule, or an infeasible split.
Apply the continuation to the empty output. A draw at supported
index `v` calls the lower fuel with the same height and due
`k-v`, preceding the continuation by the single-output operation.
Its fee is exactly the current `min v k / k`. A feasible split
enumerates `m ∈ range (c+1)`. If `k ≤ m*h`, use the
terminal split output; otherwise call the lower fuel at the
adapter's lower height and due `k-m*h`, preceding the
continuation by the split-prepend operation. Each split summand
is divided by `m!`. These are the two coefficients whose
nonnegativity is needed for comparison. Eligibility, due and
height remain natural numbers. No divisibility or rounding
hypothesis is required for this rational comparison.

The same recurrence compares two output interpretations with
a relation `R`. They have the same support, rule, integer
state transitions and fees. Assume the empty outputs are
related, terminal split outputs are related, and both prepend
operations preserve the relation. The final continuation
inequality is required only on related outputs. Induct on
fuel, generalizing height, due and the two continuations.
Stops use the corresponding relation fact. In a continuing
branch compose its prepend relation with the continuation
inequality and apply the induction hypothesis. Multiply by
the nonnegative fee and add over the same set of indexed
branches. This proves order transport for a single output
interpretation by taking equality as the relation. Linearity
over finite sums follows by expanding the same branches
and interchanging finite sums; it does not discard duplicate
outputs.

## Exact source instances

| Function | Draw support | Lower height | Output operations |
|:--|:--|:--|:--|
| `Assignment.scoreQuote` | `levels.filter (0 < · ∧ · ≤ h)` | `lower` | `noneScored`, `pushScores Unit`, and the existing `pushScores (Fin m)` in both split positions. |
| `scList` | same | same | Empty list, cons of `v`, replicate `m` copies of `h`, and prepend that list. |
| `Assignment.stages` | `Draws.live J C h` | `belowHeight J C` | `vacant`, prepend the `Unit` role, produce the `Fin m` role, and prepend the `Fin m` role. |
| `stList` | same as stages | same as stages | The empty list and the three list operations using `supportedAt J C`. |

The `scoreQuote/scList` relation is `Stamped`, using
`noStamp` and `pushStamp`. The `stages/stList` relation
is `respects chart C ∧ Shows chart cards`. The adapter needs
`respectsEmpty`, `bare`, the filter-subset proof for
`supportedAt`, and the existing prepend/show witnesses.
No relation between the two distinct support families is
assumed. The chart type lives one universe higher than
lists of naturals, so a shared evaluator and comparison
must allow both universes.

This is independent of replacing the finite endpoint sums by
new numeric literals. An adapter can prove that its old evaluator
and the shared evaluation agree by a short induction, and use
that equality only in the comparison proof. This preserves
the unfolding behavior downstream users rely on. A source-size
gain is credible only if the two ordinary-history linearity
proofs and the two Rim comparison proofs together amortize
the shared fold and equality adapters.
