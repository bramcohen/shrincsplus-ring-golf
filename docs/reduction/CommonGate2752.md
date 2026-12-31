# Common gates on a completed grid

This is the two-column comparison for the placed route in
[ReaderPopulation2752](../../src/ReaderPopulation2752.lean), census
9.1 and 9.2. The definitions of Common, Site.gate and Book.gate are
in ReaderMeasureGrid2752, ReaderMeasureGate2752 and
ReaderMeasureSchedule2752 at `bramcohen/astra-w21-measure` commit
`54313f539`. Work in Uniform2752.Reader.Prep.Measure.Common with the
opens of ReaderMeasureGrid2752.

## Statement

```lean
variable {d : Draw} {V : Type} (m : Common d V) (n : ℕ)

theorem same_families (ω : m.Grid n) (a s : Fin (2^128)) :
    (m.gates n ω a s).fams = (m.data ω.1).fs (m.opening ω.1)

theorem same_columns (ω : m.Grid n) (a s b t : Fin (2^128)) :
    (m.gates n ω a s).Δ = (m.gates n ω b t).Δ ∧
    (m.gates n ω a s).fams = (m.gates n ω b t).fams ∧
    (m.gates n ω a s).bg = (m.gates n ω b t).bg

theorem same_prescribed (ω : m.Grid n) (a s b t : Fin (2^128)) :
    let F := (m.data ω.1).fs (m.opening ω.1)
    ∀ q c, gateAt F q = some c → (F c.1).Presc c.2 →
      (m.gates n ω a s).T q = (m.gates n ω b t).T q
```

## Proof

Write j for (a,s). By Common.visit, the fine index for this column is
the triple of ω.1, j and the auxiliary choice in ω.2.2 j. By Book.gate
the site at this index is evaluated with j and the free words in that
completion. By Common.book its data, plan, options and opening are
m.data, m.plan, m.options and m.opening evaluated at ω.1. Only its
genuine answer function uses the auxiliary choice and j.
Site.gate_families at this site therefore gives same_families directly.
Its proof uses Site.replay_four, so the identity also covers the history
maps in the availability and hidden tests.

For same_columns compose Common.hΔ at the left pair with the symmetry
of Common.hΔ at the right pair. Apply the same argument to same_families.
Both background functions reduce to (m.data ω.1).bg (m.plan ω.1)
(m.options ω.1). In particular the eight Deep projections agree, and
congruence on the other projection gives equality on every history,
query and view. This includes histories outside the service run.
Common.hk is applied separately at each pair.

For same_prescribed take the second conjunct of each
[Place](../../src/ReaderPlace2752.lean) proof, namely TableWord.
State each as TableWord for the corresponding gate's fams and T.
Rewrite both family arguments using same_families **before** introducing
the cell. This puts the dependent cell type GCell F in a common fibre.
Apply both TableWord facts to the same q, c, dispatch equality and
prescription. Both right sides are (F c.1).word c.2. Transitivity with
the symmetric right equality proves the claim.

## Scope

Neither the full T functions nor the genuine answers need agree.
A free cell can carry two different completion words. The grid must
supply one common base point for all columns. Independent samples
indexed by a and s would not give the shared data used in the first
paragraph. Constructing that base law, matching the usable population
and validating its physical data remain premises. This comparison gives
no equality of unrelated owner readings or of two signing histories.
