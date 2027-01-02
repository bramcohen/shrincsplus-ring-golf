# Exact tag and frame coordinates for the installed seeded rows

Use the seeded proposal and slot of ReaderInstalledSeedPanels2752
at 0ba250999, and the moved row, seeded member table and ordered row
of ReaderSeededPopulation2752 at 226918512. The forward tag continues
to index the same physical panel and the same probability count.

## Exact decoded record at a present proposal

At a live fresh row e choose the proposal label
`(proposal a Q input e).getD b₀`, with any fixed tag b₀. Use the
decoded payload's dummy table, and use its fibre option with the
fibre of b₀ as default. The defaults are present only to type the
maps on all rows. On a live row, `row_live_fiber` supplies a decoded
fibre and `proposal_of_fiber` gives a present proposal b.

At that b take the projected record
`(seededRecord a Q input b).unshift (quarter_book (bank a Q)) key.seed`,
where `key = tagData a Q input b`. The event projection
`proposal_eq_some_iff` identifies key.raw, key.coin, key.seed, key.target
and key.fiber with the row's values. `seeded_record_alignment` already
gives the raw and coin equations. By `phiShift_spliced_inverse`,
the projected record's table is the unshifted
`spliceMsg e.2.2.1 dummy`. The fibre equation identifies its selector
with the decoded fibre at e. Thus the record is exactly `freshTag`
and satisfies `LiveTagDecode` at the seeded label on every live row.
By `tagLeaf_unshift`, the leaf used by this decoder equals the one
built from the original `seededRecord` at the same desk.

## Frame coordinate

Fix a fresh live e with proposal b and any salt/message pair l.
The current slot itself has positive weight by
`DecodedKernel.weight_pos`. Read this as positivity of the same
installed posterior product, since rowValue is the slot's decoded
payload and rowFresh is the installed usability bit. Apply
`posteriorProductWt_frame`. It yields a fibre f with
`rowValue.fiber = some f` and the exact forced-coordinate identity

    f (l, (obsHead a Q input e).2 l) = observedWords a Q e.table l.

The observed options here are those of targetDecoder at the row's
shifted table and the observed word, by the definition of obsHead.
The event projection has `rowValue.fiber = some key.fiber`, so f
is the selector of the original and projected records alike.

For a paid copy of u, take e = movedRow u. Its proposal is present
by movedRow_proposal and its live bit by movedRow_fresh. The lifted
member table at u is exactly e.table, by the definition of stripPrefix.
The coordinate `msg l.1 l.2` belongs to the installed domain. Therefore
extending the lifted member table at that query is its ordinary word,
which is the observed word in the preceding equality. This discharges
`FrameCoordinate` for the paid family. In the same family,
`matched_alignment_live` and `padCoordinate_of_memberAlignment`
give `PadCoordinate`. No equality of digest tables across two
different heads is required.
