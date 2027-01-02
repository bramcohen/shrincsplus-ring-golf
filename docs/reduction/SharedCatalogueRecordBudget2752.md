# Bound every offer heap by the catalogue's priced draw cutoffs

Assign each internal frame `j` an output budget `B j` and a half-step
cutoff `c j`. The catalogue cutoff supplies at least `B j` matches on
its line. Set the child budgets at least to `(c j+1)/2` on the left and
`c j/2` on the right. For the intended pricing use equality and choose
each cutoff from the corresponding residue clock. The root budget is
the number of offers in the prefix to price.

Along one actual seek, use the joint invariant consisting of `Walk`
for the current nonempty ideal offer suffix and `RecordBudget` for the
physical heap. `Catalog.step` preserves `Walk` at each live phase. The
bidirectional ancestor bounds of `RecordBudget.step` need just one
additional fact on a descent. At the active frame the zero cursor
allows the `Board` to give `Front`. For a nonroot frame, its pending
self-bound is strict, so its produced count is below `B j`. For the
root, the next requested key belongs to the first `B 1` keys of the
catalogue's full order. The demand witness and uniqueness identify
its ordinal and give the same strict inequality for the root's offer
count. `priced_supplier_room` now verifies the new pending child on
either parity. This proves preservation of the joint invariant through
the first stopped phase by `DetPhases.reach`.

At a root hit the preserved `Walk` emits the head key and gives
`Walk` at the same heap in phase `.seek` with ledger `L₀` for the
remaining ideal suffix. The non-strict frame bounds at the hit suffice
to restart `RecordBudget` at frame one, since it has no nonroot
ancestors. Thus induction over the actual offer tape bounds every
emitted heap. In a nonempty physical round the ideal suffix is
nonempty because the total number of physical offers is at most the
length of the selected ideal list. Subtract one from each length on
resumption. Each remaining ideal key stays within the same priced
prefix. A tape with no physical offers has no offer heap to bound.
The catalogue proof here uses the logical key order and does not need
any condition on the oracle's root answers.

On a successful tape, the charge identity uses the last accepted heap.
The weighted sum of its record counts is bounded by the weighted sum
of `B j` for the physical frame indices. Thus the exact search bill is
at most that weighted sum plus the number of offers. To finish the
ordinary WShape price, identify this frame-indexed sum with the
recursive budgets of the priced shape and supply the per-frame
cutoff inequalities from the actual residue coupling.
