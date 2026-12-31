# From recorded zeros and actual owner orders to the reader

Use R3uFacts2752 on a4561e219, ReaderOwnerIssue2752 at 37e1044fc
and the [physical reader](PhysicalUniform2752.md) from 2e6279743.
Import the three ReaderMeasure files Cylinder, Descent and Mask from
that same tree. The row definitions and sign image agree on these
branches.

## Actual carry

In Uniform2752.GiveUp.LogRows.Orders with the opens of ReaderOwnerIssue2752
and Uniform2752.Reuse.Mask.LogRows plus layoutDeep from Mask use

```lean
variable {D : Finset Query} (hb : Alias29.U2754.Images.Bank.book ⊆ D)
    (C : Calls D) (p : Digest.Place) (x : D → Ans)
structure ActualOrder where
  sp : DrawSplit ((layoutDeep D).leaf.J p)
  root : (sp.N → Ans) → Root
  ovf : (sp.N → Ans) → Prop
  small : pr (fun z => ¬ (root z).Good 0 ∨ ((root z).Good 0 ∧ ovf z)) ≤
    (Uniform2753.CountScreen.Rates.loss 0 : ℝ)
  run : ∀ v : (layoutDeep D).leaf.J p → Ans, let z := (sp.equiv v).1
    (root z).Good 0 → ¬ ovf z →
    lost (strictHit (ownerCarry hb C p x)) (matchOffer (ownerCarry hb C p x))
      (fun j => BitVec.ofFin ((sp.equiv v).2 j)) ((root z).order 0) 14 = false →
    C.ownerExitOne p (ownerCarry hb C p x) v

def actualOwner (o : ActualOrder hb C p x) : OwnerFacts (Uo₀ hb C) p x
```

Instantiate ownerOfOrders with that split and precisely ownerCarry,
including its default when rec0 fails. Use the supplied small bound.
For the run field, nb_install rewrites the replaced neighborhood to
the pair of p and v. Thus exitOne reduces to p = p and the conclusion
of run. This is an implication on that very replacement, with no
comparison between carries at unrelated keys.

## Assembly

Use decisionRows of ReaderRowsPremiseAudit2752 at 94b221625 in the
section of preparedReader. As also noted in FreeFields2752, RowsPremise
alone is automatic. Take B and B₀ both the four decision functions.
Attach the functions deterministically to the actual key by mapping
over its law. Composing the first projection with this map gives
identity, so the functor laws give equality of computations. A point
in support is a graph point. All four projections then reduce. This
cannot establish physical visibility. For a fair bit as key with a
constant exposed tag and W equal to the bit, this graph construction
works although W cannot be read from the tag. Retain all separate
physical and representation hypotheses.

In the same namespace as physicalUniform use

```lean
theorem recordedUniform {I : Type} (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (C : LogRows.Calls D) :
    let hb := (log_book_sub a).trans domain
    ∀ (runs : RecordedZeros C) (orders : ∀ p x, ActualOrder hb C p x)
      {Z : Type} [Fintype Z] (T : Tags (RawTable × Experiment.Seed D) Z)
      (rep : T.Represents (avgKeys nu (Experiment.original D)))
      (hu : ∀ k, T.live k → usable (LogRows.failure hb C k))
      (full : ∀ k, usable (LogRows.failure hb C k) → 0 < T.mass k → T.live k)
      (panels : T.B → PhysicalTag SignerLog.sub.sizes I)
      {Ω : Type} [Fintype Ω] [Nonempty Ω] {Usable : Ω → Prop} {X fee : PairValues Ω}
      {η : Ω → Fin (2^128) → Fin (2^128) → Prop} (b : T.B),
      GridBounds (LogRows.failure hb C) T Q (slots T a Q panels b) hu Usable X fee η →
      logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X) →
      ∃ r : LogReader a Q, UniformRows r
```

Apply physicalUniform with recordedTop, recordedSuffix and recordedBranch
from the single runs value, then actualOwner at each p and x, and
decisionRows on the four constant functions. Leave every later input
unchanged. In particular the chosen default, physical tag family,
score grid and transfer are still shared. This does not construct
the recorded failures, order data or physical suppliers.
