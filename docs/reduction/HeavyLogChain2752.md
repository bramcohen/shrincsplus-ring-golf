# From local visit gaps to the chronological schedule

Fix a vector of names appearing among the chosen rows. For a label i
filter the chronological positions by that name. This list is strictly
increasing and its members are exactly the positions bearing i.
Consequently a nonempty list starts with a position having no earlier
occurrence. For any head w of a suffix following v, maintain that the
suffix consists precisely of the occurrences after v. The order and
membership give v<w and no occurrence strictly between. Removing w
maintains the invariant.

For each occurrence require the interval from its date to its release
to have a common starting site and common read bits on the fibre.
For consecutive occurrences require a strict gap after release and a
delta covered by Visits.extra at the later occurrence. The suffix
invariant proves Visits.chain by induction. For an initially active
label prepend its initial run, requiring the corresponding gap and
payment only when the filtered list is nonempty. An initially absent
label starts with a fresh visit if used, and is idle otherwise. The
resulting dates are the union of the individual intervals and, for
an active label, the initial interval.

Choose a realizing row for the vector. Its tape on each label belongs
to the corresponding fibre. Apply the preceding construction with that
tape, then Visits.price_list, to obtain a cover for each label whose
date set is exactly the calculated union. Choose all those covers and
transfer the local read and optional near-bit memberships along the
date equalities. This supplies Carry.Covered. Choose these witnesses
for every realized vector, then combine with the decoding of the
chronological positions to obtain Book.Chronology.
