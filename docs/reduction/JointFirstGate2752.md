# L.3.2 — internal success and the first dispatch inequality

At 6d36b31dc2, with the corrected book. Constants measured in
JointLedgerBuild, BandCore, JointRankAtoms, HistoryProgram and
JointFirstDispatch. Paper argument. Separate the literal physical
field of FirstWitness from domination of the original source.

## Interior options

Take b < 11 and f in labels b, with the four blockSites bounded
by 65536. The installed numerical evidence for this premise is #595.
For any mode, modeForceFree returns force at most four by the
remainder bound, even on an inapplicable day. The following internal
success does not assert that the selected mode is offered.

For each tab which is built, use rankTable at bookOf b with
M = buildMaskIn b sup d. The radix argument is reflexive,
bookK is 29, 7 or 4, size is 1 or 5, after is 18 or 12 and
d ≤ 4 by the forced bound or the site index. The left side unfolds
to precisely masks coreK (bookProfiles (bookOf b)) M. Rewrite under
getD to the ideal table. For identification with the actual block
use bookOf_radix_eq and bookOf_lookup_eq in rankToken, transporting
the finite range along the radix equality. Equality of dimensions
alone would be insufficient.

For c < bookK and h in the inner core range, active is 1 or 5.
The forced weights list has length 14 and the plain one 15.
After take, every m below active is present. The forced lookup is
(d,m) with d = force. Plain zero uses (0,0). Plain positive uses
(i+1,m-1) with site i > 32c, so this tab was populated and active
is five. In every case h ≤ c+m+forced by the cell test and h ≤
after by the loop. In the last case the tab adds one forced token,
canceling the decrement of m. Thus each lookup is in the corresponding
ideal range, including when all sites vanish.

Use JointCorePackingAudit2752 on these ideal fields. For every such
cell its combined total is below 2^424, hence below the 431-bit
guard. Induct on the inner fold list with arbitrary output accumulator:
the step returns some of the accumulator extended by the two
possibly empty tagged lists. Compose with the induction hypothesis
on the tail. Repeat on the outer list. This proves existence of
the exact concatenation under some, including when the result list
is empty. Consequently the core getD fallback is never taken.
The tail calculation uses the separate divisibility proof of #588.
These facts concern construction, not an inequality for an arbitrary
physical row, slot input, or alternative missing from the menu.

## FirstWitness.physical is equality

Set b = c.2.2 / 4 and rewrite fi.f using the dispatch key equality.
By sieveLength the upperRef result has length 3 or 7, hence has
head v0 and tail xs. firstH0 is the cast of v0, firstXs is xs.
For firstH split its guard to get ages by equality or nonnegativity
and active by eliminating the zero case. Triple rows need no
out-of-range positive entry.

Fix y. Write E for EdgeLive (supported S.family c) b s y, σ for
Boundary.scale b s.2.2.1.val, R_d for rawStep at d and

    a_d = Dated.ageNum xs firstH0 firstH d / 2^231
    v d y = (if E then R_d else 0) / σ.

The scale is a positive power of 16. rawCoreStep and rawTailStep
are nonnegative by casts of natural quantities, nonnegative
denominators and the zero branches. Thus v is nonnegative.
For the program scaled at firstAt by handoff = 257/256,
unfold scaled, program, jointWeight, edgeRows and rawJointWeight.
If E fails then both sides are zero. Otherwise the left side is

    (handoff * ∑ d < 13, R_d * a_d) / handoff

and the right side is

    σ * ∑ d < 13, (R_d / σ) * a_d.

Cancel handoff on the left and distribute σ under the sum on the
right, canceling it termwise. The very same gated firstH occurs
on both sides. No inequality between gated and ungated physical
masses is needed in this field. For the successor code use nonzero
v to extract the rawStep guard.

This verifies the proposed cancellation in the handoff. It does
not establish LedgerProof.product. There the **unscaled** raw joint
weight must pay floorPrice, so a positive source term at a removed
age still needs a physical exclusion or a separate domination
argument. Nor does the cancellation prove the RowCost projection
of FirstWitness.rows. The selected site cap needs Lean certification
for a kernel proof.
