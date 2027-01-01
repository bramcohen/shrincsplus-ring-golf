# Remove the descriptor and all arrival permutations exactly

Write D = S.family.data a r and E = S.family.E a r. For an initial set
and offset tuple z, let matchBase be the conjunction of E, descKey D.base
matching c, trace c D.base = u and D.base.initCenters = z.1. Let
guardPiece sum D.g4 over orders whose vector of offsets is z.2.
The target identity is

```lean
theorem pairMarginal (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r =
      if matchBase S c u z a r then
        (∑ x, (S.family.data a r).g1 x) *
        (∏ i, ∑ x, (S.family.data a r).g2 i x) *
        guardPiece (S.family.data a r) (offsets k a r) z.2
      else 0
```

First, orderMass has total exactly one whenever the set size fits.
Map the equivalences from Fin E.card to E to the injection tuples as in
order_sum. Every nonzero tuple lies in this image. Indeed its length is
E.card by the positive test. Its labels give an injection into the subtype
E and equal cardinalities imply bijectivity. Extending the sum from the
image to all tuples therefore adds zero. Apply to each of the 44 arrival
sets via extra_limit. No directional inequality or averaging is used.

On the event rewrite pairDraw as the sum over every descriptor with an
indicator of key, trace and pair. The mass-nonzero filter can be dropped
because its omitted summands vanish. Expand DrawData.mass and exchange
the choice and descriptor sums. For each choice collapse to its filled
descriptor by sum_eq_single. The key, trace and initial set are the base
ones by definition and trace_fill. Only the guard component controls
the remaining offset test. Distribute sums over the four independent
choice spaces and apply Fintype.prod_sum to the two function spaces.
The arrival product equals one. Off event every mass is zero.

The first two sums remain essential. For instance the direct and outer
tests in slotMass can both pay. This reduction uses the actual draw
including all overlap in those terms.
