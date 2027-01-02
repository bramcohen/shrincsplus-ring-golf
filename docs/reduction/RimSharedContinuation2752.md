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

## Common readiness record

The seven fields of the ordinary and offset readiness records
have the same order and types after substituting their respective
pooled terminal value for a parameter `seed : Marked → ℚ`.
The five rollout fields are independent of that parameter.
The two base fields compare `seed s` with the same wild and
kept values. Thus a shared `ReadyFor W u k q A seed` record
can supply the entire induction, and the two existing names
can specialize it transparently to their pooled values.
Using `seed = F 0` lets the common theorem take the record
directly. The four external objects used by the pooled tariffs
need only occur in the two boundary aliases.

Check constructor and projection call sites before changing
the structure declaration. Positional constructors and record
syntax can still elaborate through each transparent alias.
The checked theorem signatures continue to name their original
readiness predicates.
