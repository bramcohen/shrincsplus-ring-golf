# The ordinary and offset Rim sweeps share their continuation

This is the focused RP-1 follow-up after the first combined
pilot. Both Rim certificates use the same `Marked` state,
the same soundness predicate, the same `RowPlan`, the same
price ledgers, and the same `pairedStep` on every continuing
row. The offset tariff changes the pooled terminal price.
It uses the original `ChainRim.pairedStep` for all positive
prefix lengths, so no offset marginalization is required in
the comparison.

Write `F : Nat → Marked → ℚ` for either original sweep.
The shared proof needs these facts.

* At phase zero, `F 0 s ≤ W.wild 0 s.base.lit` for every
  sound state, and `F 0 s ≤ W.quoted 0 s` when the row is kept.
* The physical continuing equation is exact:
  `F (p+1) s = pairedStep s q k (current u (index p))
  (A (index p) ∅ s.base.lit) (fun j n t c z =>
  F p (s.step j n t c z))`.
* The existing wild nonnegativity, majorant nonnegativity,
  safe price, wild rollout and kept rollout hold. Their
  statements are common to the two existing `Ready` types.

Induct on `p ≤ 7`. At zero the two desired conclusions are
the broad base inequality and the base selected by the
keep-test. At a positive phase, rewrite by the exact
continuing equation. The wild inequality is `fallbackBound`
applied to the wild induction hypothesis, followed by the
wild rollout. For a kept row, `pairedOrder` transports the
second induction hypothesis through the same reachable calls.
This is followed by the kept rollout. An omitted row uses
the wild inequality at that phase. There is no transport
through an infeasible partner state. The nonnegative weights
and the stopped true term are already handled by the two
existing order lemmas.

For transcription, make a theorem parameterized by `F` and
these facts. Its result remains the conjunction for the wild
and readable values. Then instantiate it in `RowPlan.checked`
and in the adjusted `checked`. Both bases and both
continuing equations are definitionally the supplying
hypotheses. Keep the original sweep definitions and both
public theorem statements. This uses no generic import and
avoids bringing the Repair history-fibre proof into either
Rim closure.

The pinned S2 venue contains both old checked theorems.
This candidate removes their duplicated induction. Its
absolute size impact still needs a pinned before/after pack.
