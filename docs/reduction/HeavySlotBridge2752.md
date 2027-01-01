# H2m first slots and boundary cases

Fix an enumerated large list xs and a small list ys all of whose
members satisfy inside. Write h(a) = pickAge xs ys a and z(a) =
coordX xs ys a. Assume each designated first slot carries role
first j i with i.val = h(a) and the point in Pins for the same pick.

## Coordinate bounds

For a large pick the filter defining arcs gives z ≤ 2^h over the
naturals. Cast to integers. The coordinate is nonnegative and h < 6.
For a small pick inside gives 0 < z < 2^h after the same cast.
Thus 0 ≤ z ≤ size h in both cases, with positive lower endpoint at
age eight. Equality at the upper endpoint implies a large pick
whose arc satisfies Direct.near, and near_age gives nearTag xs = h+1.
Two such picks coincide. Indeed near_unique gives equality of arcs,
and strict increase of lo gives nodup and hence equality of indices.

## EndCase and Front

Take one of the following hypotheses for the common lists and order.

* nearTag xs = 0. Upper equality is impossible.
* A designated large near pick is Marked with its actual age and
  ledger date. Any upper equality identifies this same pick by the
  preceding uniqueness result. Apply marked_end at that slot.
* A common freeCase holds for each row with the same first-one key,
  and every root lies at j or in Paid.dates with that lane waived.
  The first component of the key agrees with h by near_age and the
  tag field of freeCase, using the common large list. Apply waived_end.
  Its root exclusion uses the waived lane even when the upper
  equality occurs several dates after the first one.

In each case use z itself as the witness in Front. Transport the
Pins equality along i.val = h and use the bounds and endpoint
implication above. This applies to every row independently.

## Classification

For a slot in R use the designated sink inverse. Guard and arrival
are distinguished by role. For a collected slot require either
membership in the first footprint or a regular ordinary role, with
the latter anchored away from j and excluding sink roles. In the
first case Design.first supplies a pick, so the preceding result
applies. Conversely a role first j i cannot be ordinary since its
root is j. These alternatives supply split, guards, markers and
entries of Table. Rooted site uniqueness and Interior44 remain
separate physical geometry requirements.
