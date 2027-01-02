# Physical meaning of the live test (extraction)

For u ∈ B(t) define start u = 0 for an entering center and
i+1 for a date-i arrival, and l its underlying label. Take any
word w : Fin 16 whose bit i agrees with the turn-disagreement
indicator at t+i whenever l is centered then. Bits away from
the center can be arbitrary. For 0 ≤ d ≤ 4,

    Exact.live (start u) w d = true ↔ l ∈ centersAt (t+d).

Indeed l belongs to the union of entering centers and arrivals
before d iff start u ≤ d. One direction uses the given token;
in the reverse direction every claimed earlier occurrence
defines another member of B(t) with label l. By blockInjective
it is u. Thus centers before start are impossible by insideBlock.
At start the token is centered by definition or Sites.enter.

After start proceed by one-step induction. The live predicate
at d+1 is the old live predicate and bit d false, by splitting
the quantified index into d or a smaller value. If the token
was already absent it cannot arrive at d, since this would be
a second token in B(t) with a different start. Otherwise at the
common position the two children coincide iff the turn bits
agree. Distinct bits give consecutive integers modulo 2049,
hence distinct children. This proves the recurrence on both
sides. At d=4 the equality is the survivor test. The uniform
freedom on inactive bits matters when integrating the rank law:
no fictitious constraint is charged after divergence.
