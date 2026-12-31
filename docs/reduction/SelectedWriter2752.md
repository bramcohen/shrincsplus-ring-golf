# Last writer with a selected ticket

Use the namespace and opens of Uniform2752NonceDraw and the trial
notation of ReaderInstalledRunGrid2752 at
`bramcohen/astra-w22-nonce` `0254befc1`. All scopes below refer to
the same draw. The two transport lemmas used here are in
[TrialScope](TrialScope2752.md).

## Which branch applies

ReturnChoice.Source.install assigns
`some (ReturnChoice.salt (s.returns D))` to selector. Even if the
relation is empty the outer constructor is some. In particular the
proposal to supply the off argument of Match.panel on this installation
would imply some f = none, impossible by disjointness of constructors.
Taking f constant zero already shows why a default salt cannot justify
that argument. [ActiveWriter](ActiveWriter2752.md) remains applicable
to the ordinary panel when its hypotheses are independently available.

## Statements

```lean
variable {K : Type} (w : Trial K)

theorem agree_step_iff (i : ℕ) (ag : w.Agree i) :
    w.Agree (i+1) ↔
      ¬ Diff programs w.sk w.h w.p w.tree w.x (Run w.p w.tree w.x i)

theorem writer_on_draw {Ω V : Type} {N : ℕ} {D : Finset Query}
    (B : Draw Ω K V N D) (ω : {o // B.usable o}) (a s : Half)
    (onGrid : OnDraw w B ω a s)
    (advance : ∀ t < w.N, w.Agree t → w.Active t →
      IsSign w.p w.tree w.x t → w.Agree (t+1))
    (i : ℕ) (hi : i < N)
    (same : real programs (key a s) (B.oracle ω a s)
        (gridServiceP B.layer B.suffix ω) (B.tree ω) i =
      Run (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i)
    (sign : IsSign (gridServiceP B.layer B.suffix ω)
      (B.tree ω) (B.labels ω) i) (active : w.Active i) :
    ¬ Diff programs (key a s) (B.oracle ω a s)
      (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω)
      (Run (gridServiceP B.layer B.suffix ω) (B.tree ω) (B.labels ω) i)
```

## Proof

Unfold Agree at both indices. Expand the real and simulated successors
by walk_step as in Uniform2752PlayerPathReal.first_diff. Substitute ag
in the argument to follow. The resulting equality has left side
`follow programs w.sk w.h w.p (Run w.p w.tree w.x i)` and right side
`(w.p.machine w.tree).step w.x (Run w.p w.tree w.x i)`. Unfold Diff
and use classical double negation. Agreement only at the successor
would not justify the substitution.

Put H = B.oracle ω a s. On D, onGrid.hash, the usable branch of
Draw.lastTable and the in-domain branch of extend give H q = w.h q.
Rewrite the explicit grid expressions in same, sign and the goal by
the reverse of onGrid.seed, service, tree and labels, leaving H fixed.
Use onGrid.size to obtain i < w.N. Apply scope_writer w with that hash
equality, onGrid.domain, i and same to get (ag, e). If the displayed
Diff holds, e.mp gives trial Diff. But advance i at this bound, ag,
active and sign gives agreement at i+1. The forward direction of
agree_step_iff contradicts trial Diff. No exclusion or Clear premise
enters this implication.

## Supplying advance

For the installed run use SignedRow.advance with the same usable
carrier and halves as OnDraw. Its runMatch uses bank coverage, message
coverage and scanAt. The default in scanAt is harmless here because
activeTop rules out a missing scan by incompatibility of an active
successful halt with outerMiss. Match.prior then dispatches PriorNode.

* With no selector, Match.activeRows obtains the tree and boot from
  topAgreement.returned. Together with the supplied live witnesses,
  point and Match.cells these give Match.install. The same matched
  panel and supplied visits enter priorOfRows.
* With a selector, Match.selected uses the salt and packed reply at
  the active node and the matched message to prove the sign step.
  For returnRows, returnPrior supplies PriorEvidence from trialSites
  coverage, message coverage and ReturnAgreement under the installed
  construction's bank and table hypotheses. The installed relation
  must give equal salts for a common message and equal bytes for a
  common ticket, including between different messages.

This reduces the selected writer to those suppliers in §5.6–5.7 of
[the census](StepCensus2752.md). It does not establish ReturnAgreement.
For a transported member the same argument requires PriorEvidence
for that member's rows and OnDraw for its trial. Agreement for an
untransported member alone cannot be substituted.
