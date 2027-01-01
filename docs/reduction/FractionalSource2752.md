# Split the mass of a paid row among reader atoms

Use the section of source_counts in Uniform2752ReaderSource. An
observation into the entire ReaderAtom can require artificial
replication. For example take one row, one tag of weight one, and
two equiprobable atoms. Both pay one and the row costs one. Assigning
one observation to that row would require 1 ≤ 1/2 for its chosen
atom. The source bound holds with equality. Send half of the row to
each atom. This is a counterexample to necessity of the deterministic
count interface, not to its sufficiency.

```lean
theorem split_payment {A Y : Type} [Fintype A] [Fintype Y]
    (copies : Finset A) (pay : A → ℚ) (den : ℚ) (hd : 0 < den)
    (w : ℝ≥0∞) (law : ProbComp Y) (bill : Y → ℝ≥0∞)
    (flow : A → Y → ℝ≥0∞)
    (rows : ∀ i ∈ copies, castQ (pay i) ≠ 0 → castQ den⁻¹ ≤ ∑ y, flow i y)
    (columns : ∀ y, (∑ i ∈ copies, flow i y) ≤ w * Pr[= y | law])
    (cover : ∀ i ∈ copies, ∀ y, flow i y ≠ 0 → castQ (pay i) ≤ bill y) :
    castQ ((∑ i ∈ copies, pay i) / den) ≤ w * expectedValue law bill

theorem source_split (tag : PairGrid Ω → Option T.B) (pay : PairValues Ω)
    (flow : PairGrid Ω → ReaderAtom (Q-2) → ℝ≥0∞)
    (idle : ∀ i, tag i = none → pay i.1 i.2.1 i.2.2 = 0)
    (active : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Calm ∧
      ∀ i, tag i = some b → ∀ y, flow i y ≠ 0 →
        castQ (pay i.1 i.2.1 i.2.2) ≤ s.bill (gameAt F T Q z hu b) y)
    (rows : ∀ i, castQ (pay i.1 i.2.1 i.2.2) ≠ 0 →
      castQ (((Fintype.card Ω : ℚ) * (2^128 * 2^128))⁻¹) ≤ ∑ y, flow i y)
    (columns : ∀ b y, (∑ i ∈ univ.filter (fun i => tag i = some b), flow i y) ≤
      castQ (T.w b) * Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    castQ (gridMean pay) ≤ ∑ b, castQ (T.w b) * restAt F T Q z hu b
```

Pull the positive inverse denominator out of castQ. Apply cast_sum_le.
For each nonzero term replace the inverse by the row sum and
distribute. On nonzero edges increase the row charge to the atom
bill. Zero row charges and zero edges give the inequality directly.
Swap the finite sums, factor the common bill, then apply columns and
expand expectedValue. No subtraction or cancellation of infinite bills
is needed. Apply payment_grid and split_payment inside each tag.
Identify the expectation by ServiceTag.bill_mean using calm.

For a concrete construction one may partition the atom space by
the actual read transcript, including the stopping decision. In a
positive-mass cell of law mass p containing m paid copies, send from
each of those copies to atom y in the cell the mass
Pr[y] / (den * p). Its row sum is the reciprocal denominator.
If m / den ≤ w * p, the column sum is at most w * Pr[y].
Zero-mass cells must have no paid copies. This prescription needs
disjoint cells, the local count bound and coverage of payment for
every supported completion. A proof on just the observed completion
does not suffice. The physical transcript, counts and payment checks
remain separate obligations. Neither the grid nor the reader's
randomness is modified.
