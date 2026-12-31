# Exact guard order share from six multiplicities

For K and L finite and f : K → Fin 6, g : L → Fin 6, write
Fibre f d = {i // f i = d}. Define

```lean
def ways (a b : ℕ) := if a = b then a.factorial else 0
def histogram (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) : ℚ :=
  (↑(∏ d : Fin 6, ways (Fintype.card (Fibre o.2 d))
      (Fintype.card (Fibre (fun x : E => p x.val) d))) : ℚ) / E.card.factorial
theorem offsetExact (E : Finset (Fin q)) (p : Fin q → Fin 6) (o : Offsets) :
    (∑ x : InjTuple 4 (Fin q), if offsetWord p x = o then orderMass E x else 0) =
      histogram E p o
```

Use the finite type V of families of bijections between the six fibres
of f and g, respectively. Its cardinality is the product of ways since
unequal sizes admit no equivalence and equal sizes give a factorial.
Assemble a family into a bijection K ≃ L via the canonical sigma of fibres
on both sides. It preserves letters. The assembly is injective since
evaluation on any member of a given fibre recovers the component value.
Conversely any letter-preserving equivalence restricts to equivalences
on all fibres, and assembling them returns the original map.

For f = o.2 and g the restriction of p to E, project the assembled
bijection into an injection tuple of length o.1. This remains injective
and has weight 1/E.card! since the assembled bijection proves equal
cardinalities. Each tuple with nonzero summand has length o.1 by the
offset equality. Its labels lie in E, so lifting them into E gives a
bijection by the length test in orderMass. Offset equality gives letter
preservation. The tuple therefore lies in the image. Sum first on this
image, then evaluate the constant sum by the cardinality formula.
This proof handles empty orders and wrong sizes automatically, including
E.card > 4. Apply to pairMarginal with the actual guardMin to replace
the last permutation sum by six counts.
