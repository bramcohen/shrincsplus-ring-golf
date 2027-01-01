# Handoff: `neon-2` (`bramcohen/neon-2-reader-calls`)

## Done
- **Base merge (`5477dc24cd`)**: Merged `astra-w17-reader-calls` (`a4561e2197`, keeping `1e14956398` on all `SignLog*`/`HT3*` files) + 8-module `ReaderMeasure*`/`ReaderPM*` closure from `astra-w21-measure` (`c4d804516f`) onto `bramcohen/carbon-3-int3-signer` (`1e14956398`).
- **Batch 1 (M1–M3, Risk #2 `Reader.fo`) pushed @ `98f5cdb735`**:
  - `src/ReaderPhysicalExit2752.lean` (M1)
  - `src/ReaderJointReset2752.lean` (M2)
  - `src/ReaderFocusedPrepared2752.lean` (M3, exports `focusedOwnerFacts`)

## In Progress / Next Step
- Finishing **M4 (`src/ReaderPaidTrace2752.lean`)**: completing `before_reveal_avoids` (no-`sorry` `rev` branch + `cut_avoids_result`), then pushing M4 and writing **M5 (`src/ReaderPaidCylinder2752.lean`)** for unconditional `Reader.{ft, fs, fb, fo}` on one shared `Calls D`.
- Pending census fold-ins on `bramcohen/neon-2-census-0101`: `carbon-1` (`188c2af97b`), `neon-1` (`994f58a288`, `8837cf826e`), `carbon-2` (`f5232030e8`, `21389ccf9f`), `carbon-3` (`6918218ef6`, `6ba7120bbf`).

## Open Questions
- Awaiting Batch 1 VM build results on M1–M3 (`98f5cdb735`).
