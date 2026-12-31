# Premise audit for the three low bills

This reviews the 354 stage 5 and 6 entries in LowBillCensus2752 at
3ceea05f9. Pins are main 9b5586cc3, source 275c88ebb, interior
5efba78c4 and trace 28d1f6740. This is a source review. Stage 5
does not assert that a queued declaration has passed the kernel.

## Retained

The last step in LowBalance2752 is an implication. To use it one must
supply all three prices. At the source pin the exact path is

    finalCertificate = true
      → DirectNumerators ∧ WalkNumerators
      → (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000.

The arrows are final_sound and retain_of_numerators, composed by
retain_final. The first input remains open. The equalities through
numeratorCertificate transport a Boolean value, including false.
split_check partitions a list but supplies no positive check. The
direct_budget bound only takes the load. retain_of_numerators composes
each supplied direct comparison with that bound. FixedUnit.receipts
consumes the width comparisons and their payments. source_walk and
source_joined have a WidthRows parameter. For large loads the separate
structural comparison uses joined_large and entire with flightUpper.
The required check_grid and ready_grid are available for arbitrary cuts
and load in Uniform2752WalkGuardGrid.

At q = 3 finalDirectProbe states finalRow 2 = true. Unfolding finalRow
leaves just the direct comparison. At q = 6 finalWalkProbe states
finalWidths 5 = true, one packed test. The three separate inequalities
are not its statement. checkWidths_iff applies to checkWidths. To obtain
those inequalities in isolation one must also transport finalWidths
through the score changes at this load. Alternatively use final_sound
once the whole list is proved. Count all three unpacked obligations as
paper steps and keep the probe as evidence only.

## Interior

Family.cover takes a family with paid fields. Source.pays proves the
four payments via first_paid, slot_paid, order_sum and guard_sum.
Source.covers uses this construction. The tape and placement arguments
supply source facts. Helpers.h₁ through h₄ and Helpers.cover are
available. joint_of_rows still needs the priced rows.

SourceCheck.bound takes a witness d. Its proof constructs Certificate
by copying d.atDate, ends, fit, mix, nn, first, other, recur and eval,
lifting positivity and unpacking d.slices on supported traces. In
particular first and other quantify over every state. state_size proves
cardinality 6032. trace_marks uses g.mark = mark. Neither produces
the PhysicalDate proofs. sourceSlices takes Quoted including its code,
law, fit and price. The arrival inequalities take caps and nonnegative
weights. BandProof.bound uses checks, recurrence, evaluation, trace and
payment supplied by a BandProof. These are conditional interfaces.

For a nonzero orderMass the defining branch identifies the tuple
length h with the cardinality of the chosen set. Its weight is 1/h!.
guard_sum pays for the ordering on the cover side. projectedCost
already takes the coefficient g^h/(h! · 2048^h) on its left for an
injective projection. Thus the physical payment must carry the existing
factor into that coefficient exactly once. Multiplying by another
reciprocal would halve the weight already at h = 2. The application to
the physical sum remains open, as does the construction of the matched
words, injection and price hypotheses for Layout.priced_sel.

Finally exactTotal takes 257 · exactSum f ≤ 572283269120. The spill
calculation proves the consequent conditional on that comparison for
the same kernel f as the local checks.

## Late

Uniform2752LatePort dispatches lowTicks2752 by the twelve width and
load cases. lo2752 feeds Six.weighted, lateDirect2752 and
weightedIncompleteClosed feed weightedLate, and lateBatched2752
composes with batched_late_le_cap. lateSum2752 has no remaining
price hypothesis. This closes the late input of §6.4 alone.
