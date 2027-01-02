# Public replies for the focused owner success proof

Fix a reached row and the actual shifted table of the paid
cascade. Define its focused hash using the existing
`Owner.extend` of the selected leaf block after applying
`FocusedOwner.focus E`. This is the hash in the actual
`paidBase.ownerExitOne` predicate.

An `Ordered.publicAt p q` query is direct and is classified
at `.leaf p`. The direct mode puts it in the bank and hence
in the reader domain. The row classification gives its exact
leaf-block coordinate. Its direct header has low byte 0 or
4, so it cannot be a quarter ring query. Therefore the
focus retains it and the quarter shift leaves it fixed.
Coefficient installation also leaves this classified query
fixed, by `reference_on_row`. Finally `DirectGate.read`
identifies the snapshot reference reply with the actual
fitted physical reply. Hence the focused hash and the
physical trial agree on all `Ordered.publicAt` queries at
the selected place.

For a returned offer, suppose the focused entry is a
`LocalSeek` at the paid carry and that the physical owner
vector equals the vector at the canonical zeros under this
focused hash. The focused-entry specification already gives
its high-state predicate. Apply `ReturnedOffer.mixedReturn`
with the public agreement above. The resulting focused
prefix returns one at an owner resume address. By
`Ordered.atOne` it witnesses the first exit in the
`paidBase.ownerExitOne` definition. This proves owner
success at the exact carried value obtained from the
reached paid cascade.

The premises left by this argument are the local-seek
invariant for this specific synthetic entry and the
owner-vector comparison at the actual reached place.
The public queries require neither a full-row equality
nor an additional caller premise. Existing
`examinedVector` only yields componentwise agreement
at examined ranks; it is insufficient by itself for
the full-vector premise of `mixedReturn`.
