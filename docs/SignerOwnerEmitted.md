# Computing all 180 fields for a selected owner offer

[SignOwnerEmitted](../src/SignOwnerEmitted.lean) proves
`Attached.Route.Records.emit_from_memory` in
`Alias29.U2752.Signer.Scan`. Given a selected offer, it identifies the
signature in the 2752 bytes starting at address 80. The theorem
constructs the signature from the pre-offer inputs, the earlier
traversal records and the reply to the actual HASH query.

* Fields 0 through 143 are `OwnerFinish.input`. The opening supplies
  the two menu marks, the ring nonce and the 21 selected HT0 marks.
  All other inputs in that range come from the stored triples.
  [SourceBounds.ranges](SignOwnerRanges.md) proves the required bounds
  independently of which marks the reply selects.
* Fields 144 through 179 are the 36 sibling quotients.
  [Earlier.siblingAt](../src/SignOwnerPathInputs.lean) reverses the
  wire index and uses the profile's traversal boundaries to select
  the input record for that slot. `source_eq` and `source_at` prove
  that the record exists and is uniquely determined. `Records.path_eq`
  identifies the entire dependent path with the one computed from
  these records.

`Records.emittedFields` and `Records.emittedNumber` give the ordered
list and its reference packed integer. For each index `j < 2752`,
`Emitted.byte` proves that the byte read from address `80 + j` equals
the corresponding little-endian digit of that integer. The same
execution succeeds, returns the typed signature under `Wire.unpack`,
and uses one compression and at most 97,339 cycles. The sharper
profile-dependent bound is `676 * ownerHeight + 93283`.

The [selected-offer conditions](SignerPathSelected.md) still apply.
They include the incoming path records, table, ring selectors, valid
tree and menu links, zero padding at the live scan, an accepted reply
and no veto. The 36 sibling values must each be below `131 * 2^120`.
For the fixed fields, `emit_from_memory` uses the pre-offer source
bounds. The alternative `emit` accepts the bounds for just the values
used with the actual reply. These results start at the offer count test
and do not establish that a search reaches a selected offer.

[Emitted.round_trip](SignerVerifier2752.md) connects this buffer to
the submitted verifier under the original scan and salt preservation
conditions.
