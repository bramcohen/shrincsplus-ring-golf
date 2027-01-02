# RL-42. Winner observations and evidence on one paid population

Work in Uniform2752.Reader.ConcretePopulation.ConcretePopulationSpec with
S, f and ordered as in Uniform2752NonceWinnerConcrete. Write V for
S.winnerSpec f ordered and T for (tg a Q input sel).T. Use the same
paidBase for F and tg throughout.

For a finite set X of grid points, an observation y and a rational
denominator d ≥ 0, use the following disjoint sum identity.

```lean
theorem event_cast {I Y : Type} (X : Finset I) (obs : I → Y)
    (U : Finset Y) (d : ℚ) (hd : 0 ≤ d) :
    castQ (((X.filter fun i => obs i ∈ U).card : ℚ) / d) =
      ∑ y ∈ U, castQ (((X.filter fun i => obs i = y).card : ℚ) / d)
```

Partition the filtered domain by obs into fibers indexed by U. In the
fiber y ∈ U the membership filter is redundant. Cast the sum of cardinals,
distribute division and use additivity of ENNReal.ofReal on nonnegative
terms. This includes the empty event and a zero denominator.

For installed_rows take the following conjunction with V.memberTab
installed and slots at the given panels and b₀.

* IssuedEvidence V.rows Q (sites a Q) V.back (trials a Q).
* PaidInactiveSuccess (winnerData input S.d f (bank a Q) Q)
  (offerInputs input f) (bank a Q) Q (sites a Q) V.back (trials a Q).
* The inactive cardinal identity V.count.
* For every b₀, tag b and finite set U of ReaderAtom (Q - 2), the cast
  normalized cardinal of grid points with gridTag = some b and gridObs
  in U is the sum over y in U of castQ (T.w b) times the probability of
  y under atomLaw for gameAt and optionsAt on those slots.

Use winnerEvidence with V.back and messages a Q for the first two
conjuncts. The winner update changes the direct data but leaves the
matched member table definitionally equal. V.count applies to the same
physical draw. For the last conjunct use event_cast with X the points
tagged b and d the grid denominator, then observation_count with
V.rowCount b₀ and V.hRows. The latter row theorem transports the fresh
counts by the selected permutation. This uses equality before any
relaxation to an inequality. The freshRowCount field of the input spec
remains a premise. No replacement of V.back by S.back is justified or
needed.
