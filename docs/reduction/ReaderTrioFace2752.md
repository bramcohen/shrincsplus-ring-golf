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

## Raw linked comparison against c666ba424

At 9f2138d9b LatestWide occupies 10732 B and FaceWide 10356 B,
together 21088 B versus 33549 B. This is 1115 below the 22203
allocation before accounting for clients. Extensions and TwinJoint
add a net 22 B. Counting each local src import once, TwinJoint
alone grows from 2098412 to 2101887 B by picking up FaceWide and
ExtensionSplit. Extensions includes TwinJoint. Their union shrinks
from 2130409 to 2117970 B across the same 533 modules, a 12439 B
raw reduction. The optional 10004 B TrioOptionalWide is outside
both roots. Combined with that module the raw reduction is 2435 B.
The multiset of axiom queries across the two wide files and the
optional file matches the original. All 78 literals were taken
in ascending key order. No additional allocation credit claimed.
