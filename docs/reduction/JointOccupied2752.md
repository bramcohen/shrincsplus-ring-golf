# Occupied terms in an ordinary slot

In Joint.History let p,w,u,v be the arguments of slotMass. The target is

    slotExact (S : SlotData) (t : ℕ) (ht : t < 44) (bit : S.side ≤ 1) :
      (∑ x, slotMass p w u v S t x) = slotBill p w u v S t

Use the inverse of OrdTerm.code on the disjoint sum, with the first three
indices selecting unit, direct and outer. Keep all three scalar terms.
In particular, the two visit predicates are tested independently. Taking
an exclusive choice between visits would lose one when both are true.

Write E and L for the common enabling conditions of earlyPoly and
lateTree before the conditions on the individual term. For E add the
sum of earlyCoeff over subsets of the occupied grid of size at most four.
For L add the cardinality of the forest at height 44-t and the given side
filtered by occupancy of every requested marker at t+2.

To justify both replacements let P define the subtype and Q be the active
test on a raw term. If a finite set T has membership P x ∧ Q x, filter
the subtype by Q and project by Subtype.val. This is a bijection to T.
For early terms use powerset membership. For late terms use late_mem
under L, ht and bit. Thus no assumption on the ambient number of late
terms or on positivity of the weights is necessary.

    pairOccupied (S : Source k q) (c : Case) (u : Trace11)
        (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
        pairDraw S.family c u z a r = occupiedBill S c u z a r

Define occupiedBill to vanish off matchBase. On matchBase multiply firstBill
by the product of the 44 slotBill values and the guard histogram from
pairHistogram. The event supplies Recipe.Facts, hence the length bound
for firstExact and each required side bound. This eliminates all sums
over OrdTerm without any claim yet on the average over tickets.
