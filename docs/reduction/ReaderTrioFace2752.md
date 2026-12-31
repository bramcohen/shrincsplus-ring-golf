# Trio clients sharing the face estimate

W21.128 implements TrioFaceOnly2752 at 04844c579 on c666ba424.
Keep chargeThree's statement. Sum chargeRowFace at indices 6, 7,
8 and use the closed comparison of the three markFeeFace terms
with 352614/10^9. The existing rounded numerators at scale 10^12
give 106090768 + 115840691 + 116180573 = 338112032 ≤ 352614000.
Use the unrounded terms directly for this comparison and markAll.
Redirect TwinJoint to FaceWide. Place the unused 496 calculation
and the rounded statements with their queries in a separate module.

WideLoad expands to the same ordered disjunction from 10 to 22.
For each table, the lower guard returns one below 10. Otherwise
subtracting ten selects the original entry at indices 0 through
12 and the default one above that. The only positiveWide calls
are in digitsWide with WideLoad in scope. Split on this hypothesis
and both Booleans. Check literal order, the two linked roots and
query preservation. Compare to the reuse commit without booking
the same discount twice.
