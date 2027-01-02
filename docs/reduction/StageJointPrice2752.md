# CERT.3.2.6.C — apply the sheet prices to joint stage bounds

The inputs to hstage0 through hstage3 use distinct entry
events and success continuations. Their pricing arithmetic is
already in SignLogCapMomentStages2752. The joint-product split
can use exactly those coefficients while accepting a Good
predicate on the actual enlarged sample.

For stage 0 the ordinary moment cap is zWidth w times the
CountScreen multiplier divided by 10^10. Its hard moment cap is
zWidth w times priceQ 1250000. The success continuation is
priceQ 154. For stages 1, 2 and 3 the ordinary moment cap is
ordinaryPrice s times the CountScreen multiplier divided by
10^10, and the hard moment cap is hardPrice s. Their success
continuations are y0AtWidthQ, y1AtWidthQ and y2AtWidthQ. The
failure continuation throughout is nextValAt quotes15 j.

Use stageBadQ s for the bad-success mass. The failure mass cap
is stageFailQ s at stages 0 and 1, and stageBadQ s + stageVetoQ s
at 2 and 3. The combination

    (ordinary + hard * badMass) * successQuote
      + hard * failMass * failureQuote

is respectively y0AtWidthQ, y1AtWidthQ, y2AtWidthQ or
y3AtWidthQ. Use the existing four coefficient equations in
SignLogCapMomentStages2752, taking their proofs into one
stage-indexed theorem and using it in both interfaces.
Nonnegativity of the success quotes and failure quote is
already proved there. The hard quotes are nonnegative since
the corresponding blockRate powers are nonnegative and the
four hard bound theorems dominate those powers.

The joint form should accept the already priced good-success
moment with these ordinary constants. For the owner this
permits the local carry to vary across entry cylinders. The
owner_ideal_bound may first be applied at each actual carry,
then the common numerical cap is summed by the
joint-cylinder comparison. A single witness acceptance
function for every cylinder is unnecessary.

Apply stage_joint_succ_fail_split with the three joint moments
and the physical pointwise hard bound. Rewrite the resulting
coefficient by the stage-indexed equality. This gives the
physical cost moment with the same sheet quote. To instantiate
all four actual hstage inputs, use their exact trace predicates
and previous-success restrictions. Stages 0 through 2 use the
existing equality between nested trace/entry indicators and
the conjoined indicator. Stage 3 uses the existing final
hsub mass comparison. The actual installed joint moments are
still supplied by the corresponding traversal and defect-cover
proofs.
