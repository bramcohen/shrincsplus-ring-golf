# R.14.1 with row-dependent cache replies

Transcribe the argument of ReaderColumnMaskOnly2752 (PR #639) using the
existing AllRow.stable and Freedom.project. Use the full permutation
transport of 705bf85c69072c3b5e997ceb137acf358205a255. The permutation
preserves coins on every row. Its restriction to live rows supplies the
mask and fixed-table identities.

At a fixed ordinary hash, change only the two reply functions of the point
owner. The table and vector in PointOwner.offers are definitionally the same.
Mapping each unary reply to its index gives unary. Mapping each binary
reply to the index pair gives binary when both slots are selected and the
empty list otherwise. Composing with source preserves order and multiplicity.
The match test factors through the source projection. Thus membership of
a matching candidate is unchanged, also after paint by Freedom.paintPresc.
Only the middle prescription requires this argument. The other projections
and the deep layer are definitionally unchanged.

Use AllRow.mask_congr for the remaining fields, then AllRow.memberMask.
On the reference row AllRow.stable already supplies the overlay comparison.
This avoids comparing replies on distinct rows. The fixed-table identity
is AllRow.memberFixed. Transport to the winner by winnerColumnLaw.

The remaining integration gaps for an arbitrary reader are the decoder
marginal, per-base counts, decoded seed and salt agreement, and equality of
the recorded, examined, keep and fixed predicates with the reference menu.
The pinData specialization supplies the last two groups by construction.
It does not identify an arbitrary existing row with that recipe.
