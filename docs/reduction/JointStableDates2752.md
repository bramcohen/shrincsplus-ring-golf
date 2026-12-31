# Stable positions in a block (6.2.2.13)

Put L = Σ i : Fin 4, ↥(E i) and g = Sigma.fst. At i the map
y ↦ ⟨⟨i,y⟩,rfl⟩ is a bijection from E i to Fibre g i. To invert,
eliminate the equality of tags and return the label. In particular
two occurrences of one label on distinct dates are different here.

For d : Fin m → Fin 4 with correct counts, the ordered finite type
Fibre d i has cardinality (E i).card. Sort its universe to obtain
an increasing equivalence s i : Fin (E i).card ≃ Fibre d i.
Projecting away the proof of membership in the universe keeps
the same strict order. A listing p i produces the matching

    x ↦ tag i (p i ((s i).symm x)).

This is equivalence transport on the domain and codomain, hence
a bijection on the spaces of equivalences. Taking the dependent
product gives b d in JointInterleave. At position (s i j).val
the assembled label is ⟨i,p i j⟩, by restricting the assembled
equivalence to its known date and cancelling s i. These equations
give a stable reading of the four lists, including empty lists.
The order-family cardinal is the product of factorials by the
dependent product rule. Consequently JointTupleOrders followed
by JointInterleave yields the full-order average for any payoff
agreeing at those assembled orders.
