# Thin import boundary for the rim physical invoice

The proposed RP-1 import cut keeps `Uniform2754ChainRimPostLagLoad` and its `Uniform2754ChainRimLedger` import. Replace its `Uniform2754OutsideTripleOwnerKeepTotal` import with `Uniform2754OutsideTripleEdgePrice` and `Uniform2754OutsideTripleInteriorCell`. The original declarations of `ordered`, `residual`, and `rest` remain reachable, as do `Edge.edgeBound`, `interiorTiny`, `signedOutside`, and `rebate_nonneg`.

Three call sites currently get `Age.inactive` through the removed owner import. Its defining module, `Uniform2754OutsideTripleSharpTotal`, leaves the local invoice closure under the proposed imports. Each call site uses one of two narrower consequences.

## The zero cases

Use the existing `j : Fin 44`, `k : Fin 3`, and `i : Fin 28` of `Ordinary2754.Triple.ordered`.

- If `¬inRange j`, then `ordered j k i = 0`. Unfold `ordered` in `Uniform2754OrdinaryHistorySplitThree`. If `3 ≤ i.val+1` is false, the outer dependent branch is zero. If it is true, the inner branch at `inRange j` is zero.
- If `¬4 ≤ i.val+1`, then `ordered j k i = 0`. When `¬3 ≤ i.val+1`, the outer branch is zero again. Otherwise natural arithmetic gives `i.val = 2`. Use `Fin.ext` to identify `i` with `(2 : Fin 28)` and take the second conjunct of `Major.tripleZero j k`.

The second proof uses the existing theorem in `Uniform2754OutsideTripleMajorGate`, which remains reachable from `Uniform2754OutsideTripleEdgePrice`. Both new statements can live in the existing `Triple.Repair.Lag` namespace. The small-load statement must be visible to the downstream `Triple.Repair.Lag.Physical` namespace.

In `Lag.charge`, use the small-load statement in the inside/small branch and the outside-range statement in the outside branch. In `Lag.Physical.tiny`, use the small-load statement to rewrite the ordered upper bound for `occurrenceCost (shape j.val 3)`. Then use `deepSplit` and the same `interiorTiny` bound for the residual term. This preserves the existing statement of `Physical.Valid` on `occurrenceCost (deepAt j.val)`, the separate `Lag.Valid` on ordered plus residual, and the bounds in `invoice` and `pooled`.

## Source footprint and verification boundary

On both `23bac3640` and `4898dcfc8`, the import substitution exposes 125 modules with 529,215 raw source bytes in `Uniform2752CertificateReduced`. The `Images2752` closure is equal before and after the substitution. On `23bac3640`, applying all five Heavy/Late/low/rank/scalar provider cuts first leaves the same exposure. The narrow zero lemmas are proof changes on top of that header substitution. This is part of the RP-1 residual inventory.

The audit checked module headers and the referenced source definitions. Transcription should check `Uniform2754ChainRimPostLagLoad`, `Uniform2754ChainPhysicalInvoice` and both roots, where other consumers may depend on the old transitive imports. Use a matched package measurement to price the realized cut.
