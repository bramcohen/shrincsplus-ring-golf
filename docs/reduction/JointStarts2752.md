# Conditional draw law at date zero

Let U = 16 · 2^k.val. For every target r and prescribed initial set I,
partition a bucket into its q owners and all remaining coordinates.
The ticket equivalence draw gives this bijection by reassociating
(owner, turns) and the other coordinates. At time zero the path position
is the owner, so centersAt is exactly Boundary.centerSet on the owners.

Define startMean k I f to average in this order

1. target r,
2. owner vectors x with Boundary.centerSet (Event.owner k r) x = I,
3. all remaining helper coordinates, independently.

No independence of f from any field is required. By Boundary.fixed_centers
the middle set has size (U-1)^(q-I.card), positive even when I is full.
If f vanishes off this event, the inner average over all U^q owner vectors
is its restricted average times (U-1)^(q-I.card)/U^q, by sum_subset.
This factor is independent of r. Interchange the two original sums,
transport helper buckets by the bijection and cancel U^q to obtain

    startsExact (k : Fin 3) (I : Finset (Fin q)) (f : Draw q)
        (off : ∀ a r, centersAt k a r 0 ≠ I → f a r = 0) :
        normalized k f =
          ((16*2^k.val-1 : ℕ) : ℚ)^(q-I.card) * (startMean k I f * 2^200)

For occupiedBill, matchBase requires precisely I because measured stores
centersAt at time zero. Apply pairOccupied and cancel the positive
initial factor on both sides for I of the specified cardinality.

    startTests_iff (hg : ∀ i, 0 ≤ g i) :
      StartTests S c u g w ↔ ScalarQuote S c u g w

StartTests keeps the nonnegative row prices and viable representatives
of MinimalTests. The comparison for each I and representative o is

    startMean k I (occupiedBill S c u (I,o)) * 2^200 ≤
      guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
        ∏ i, rowPrice k q u g w i

The remaining inequality is conditional on an individual center set.
Averaging over all sets of that size would require further justification.
