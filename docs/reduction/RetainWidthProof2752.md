# Width inequalities for the corrected Walk at 2,752

Use the direct width sum and glue of [WalkPort](WalkPort2752.md)
with the [corrected allowances](Uniform2754WorkerThreeWalkBill2752.md).
The common rescaling in [RetainRefinedCaps2752](RetainRefinedCaps2752.md)
gives a separate integer threshold at each of the 69 entries.

At fixed width, the eighth ticket is zero by the initial mask
calculation at every position. Sum the other seven tickets using the
position theorem and move the width multiplier outside. Apply the
forward inequality before reinstating the multiplier. Combining the
two charges over the common final unit gives exactly the natural
comparison for this width. The grouped replay calculates the same
numerator as the two charges, with all six upward roundings included.
No allowance is needed for rounding the stages individually to ticks.

Three such inequalities give the joined bound when the subtotal
dominates joined. At loads 6 through 19 this is the existing equality
with settingsAt. The remaining nine need the measured-to-deck bridge
and the guard proofs for their cutoffs. The width result itself does
not require these later obligations.
