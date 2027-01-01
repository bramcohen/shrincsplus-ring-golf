# Handoff: `neon-2` (`bramcohen/neon-2-reader-agree`)

## Done
- **Base (`2a43b2f449`)**: Branched `bramcohen/neon-2-reader-agree` from `bramcohen/neon-2-reader-partial` (`cdb84ff76b`) merged cleanly with `bramcohen/neon-2-reader-calls` (`a9b0ebcf9f`), plus the 408-module non-retired closure from `origin/bramcohen/astra-w22-nonce` (`90e738c019`) with 0 edits to `reader-partial` / `a9b0ebcf9f` and 0 unresolved imports.
- **Bridge 1 (`src/ReaderInstalledPanel2752.lean`)**: Added backwards-compatible `accepted : P → Prop := fun _ => True` + `digestAccepted` / `digestAccepted_eq_digest` while keeping `selector = none` (`reply = issue`) and `Match.cells` intact.
- **Bridge 2 (`src/ReaderInstalledIssued2752.lean`)**: Defined `Signing.IssuedAt`, proved `Match.issue_advance`, defined `SignedRow.IssuedEvidence`, and proved `SignedRow.advance_of_issued` on `selector = none` (`1.1.1.13.4.8.2,6`, `5.6.4.1`).

## In Progress / Next Step
- **Bridge 3 (`src/Uniform2752NonceOpeningWinner.lean`)**: Strengthened `paidSplit` failure exclusions + `Past.winner` + `from_offer` + `message_eq` → `opening = some (issuedKey w m z)`.
- **Bridge 4 (`src/Uniform2752NonceTracedReceipt.lean`)**: `Receipt.Traced`, `tracedOf`, `ProducedAgreement`.
- **Bridge 5 (`src/Uniform2752NonceCatalogMatch.lean`)**: `DirectGate` + `MarkRead` + `PaintedAt` + `TreeEq` → `(r.rows q).bind (·.pack q) = some z`.
- **Bridge 6 (`src/Uniform2752ReaderAgreeStep2752.lean`)**: Discharge `BoundsOpenHypotheses.agreeStep` + `scannedPopulation` `PriorEvidence` on one `selector = none` draw.

## Open Questions
- None; pushing after each bridge stage.
