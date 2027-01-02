# The first digest of a fitted trial is fixed by its source

For a source (s) and message (m), define the first salt from
`starts s.salt m` and the initial remaining salt index (2^{25}-1).
Read the message query at that salt under (s.hash) and apply
`pick (mark s.pair)`. This defines the source's first pick at (m).

For any fitted trial, `starts_eq` identifies its actual salt start
with `starts s.salt m`. The fitted coverage, attachment, salt and
keep witnesses are precisely the premises of that theorem. Unfold
`saltAt` at index zero and substitute the start equality. Then
`Source.pickAt` equates the actual first digest pick to the source
pick defined above.

Consequently, a fitted trial and message choosing (p) exist exactly
when the source has a fitted trial and some message has source first
pick (p). For the reverse implication, take any fitted trial and
the message witnessing the source pick. The two directions use the
same equality, with opposite orientations.

This isolates the remaining availability obligation on the source's
message replies and salt schedule. Changing the fitted trial cannot
change its first pick at the same source and message. In particular,
overwriting a message-frame answer to produce a different first pick
cannot preserve this source's Fits contract. The source applicability
theorem needs a fitted witness and a message whose canonical first
pick is the measured place.
