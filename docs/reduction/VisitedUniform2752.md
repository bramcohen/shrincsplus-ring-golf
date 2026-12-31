# One visited reader on the extended log domain

Combine [CarryOwner](CarryOwner2752.md) and
[RecordedUniform](RecordedUniform2752.md). The following two
statements use the same opens as physicalUniform, with
OwnerModel open and legacy2752 from Alias29.U2752.

```lean
theorem domainForRows (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (extra : Finset ShrincsGolf.Query) :
    ∃ D : Finset ShrincsGolf.Query, logDomain a ⊆ D ∧ extra ⊆ D ∧
      ∀ q : ShrincsGolf.Query, q.1 = 0 → q ∈ D
```

Take the union of the first two sets and the image of all 64-byte
strings under the function mapping y to the query (0,y). For the
last inclusion destruct the dependent pair and substitute the first
index, then use the second component as witness. This is a finite
domain argument. No enumeration of that set at verification time
is proposed. Select D before building the calls and never enlarge
it under a previously chosen tag law.

```lean
theorem visitedUniform {I : Type} (a : ShrincsGolf.Adversary SignerLog.sub.sizes)
    (Q : ℕ) (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D)
    (one : ∀ q : ShrincsGolf.Query, q.1 = 0 → q ∈ D)
    (base : LogRows.Calls D) (visits : PaidVisits base)
    (σ : ∀ p, Fin (Uniform2752.CountScreen.newCT 0) → Equiv.Perm (J D p))
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    let C := orderCalls base σ input
    let hb := (log_book_sub a).trans domain
    ∀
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

Since orderCalls updates only ownerExitOne, each of the three zero
functions and each paid row index is unchanged by reduction. Transfer
the three individual fields of visits.records. In particular this
does not require an equality of Calls records. Apply recordedTop,
recordedSuffix and recordedBranch on C. Apply orderOwner on base
with the chosen permutation and input. Use decisionRows on the
resulting four constant functions, and finish by physicalUniform.
The failure function in the hypotheses must use C throughout.
A proof for the original base may have different leaf exits even
though it agrees on all three upper fields.

This replaces the separate order inputs in the preceding construction
for this family of calls only. The paid visits, compatibility of
the isolated predicates with the physical rows, representation,
live and full conditions, panels, bound and transfer remain to be
constructed. The universal supply of such readers and the three
numeric premises of the final theorem are not assumed discharged.
