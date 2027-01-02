# RL-41. Grid proof of the first two suffix inputs

This is a variant of sections 2 and 3 of Carbon3SuffixBillRepair2752
at f6d3747381. Use the installed arguments and notation of
ConcretePopulationSpec, with T = (tg a Q input sel).T.

```lean
theorem gridTag_eq_none_iff_unusable
    (i : PairGrid (S.P.space (Q - 6))) :
    gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N)
      S.P S.tagRow i = none ↔ ¬ S.B.usable i.1

def usableEta {Ω : Type} (Us : Ω → Prop) (η : Ω → Half → Half → Prop)
    (ω : Ω) (x y : Half) : Prop := Us ω ∧ η ω x y
```

Let G be the pair grid, n its cardinal, A the tagged points and U the
points with usable first coordinate. We have A ⊆ U by idle_of_unusable.
For each b take the default to be b itself in observation_count. Sum
over y in ReaderAtom, using card_eq_sum_card_fiberwise on the points
tagged some b and expectedValue of the constant one under atomLaw.
Since castQ is additive and injective on nonnegative inputs we get
card(tag = some b) / n = T.w b. The denominator is the cardinal of
the product by card_prod and card_fin, positive by S.neSpace.

Reindex A by the Option-valued tag. Its none fiber is empty and the
some fibers have the counts above. Hence |A| = n ∑ b, T.w b.
By tag_total this is n (1 − lostMass). Independently the unused points
are the product of unused first coordinates with both halves. S.count
and complement counting give |U| = n (1 − lostMass). Finite inclusion
and equality give A = U. This proof needs neither an inhabited tag
index nor any separate bound on lostMass.

For η use usableEta S.B.usable η. Off-tag impossibility follows by the
forward implication. On the usable subtype projecting the conjunction
and pairing with the subtype property give equality of propositions.
For the on-tag hit implication retain the right conjunct. This does
not assert that the unrestricted event vanished off-tag.
