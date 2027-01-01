# Handoff: `neon-2` (`bramcohen/neon-2-reader-calls`)

## Done
- **Base merge (`5477dc24cd`)**: Merged `astra-w17-reader-calls` (`a4561e2197`, keeping `1e14956398` on all `SignLog*`/`HT3*` files) + 8-module `ReaderMeasure*`/`ReaderPM*` closure from `astra-w21-measure` (`c4d804516f`) onto `bramcohen/carbon-3-int3-signer` (`1e14956398`).
- **All 5 modules of `carbon-3`'s Reader plan (`M1–M5`) written and pushed on `bramcohen/neon-2-reader-calls`**:
  - **M1 (`src/ReaderPhysicalExit2752.lean`, `7a1f66a48e`)**: `TreeExit`, `zeroExit`, `noLaterExit`, `exitUnique`, `at_return`.
  - **M2 (`src/ReaderJointReset2752.lean`, `fec3a9b6e7`)**: `SyntheticData`, `PostSeek`, `jointIsolatedStart`, `focusedEntry`.
  - **M3 (`src/ReaderFocusedPrepared2752.lean`, `98f5cdb735`)**: `TreeModel.evalPhys_region`, `E`, `focus`, `focusedCalls`, `focused_port_in_E`, `focused_draw_in_E`, `synthetic_prepared`, `first_of_prepared`, `focusedOwnerFacts` (**`Reader.fo`**).
  - **M4 (`src/ReaderPaidTrace2752.lean`, `438a771896`)**: Sidecar `PaidRow` `togetherPaid` (0 edits to `SignLogPacketClass2752`) + `cut_avoids_result`.
  - **M5 (`src/ReaderPaidCylinder2752.lean`)**: `startsPaid`, `paidHit`, `showsOpp`, `replayed_hit`, `paid_common`, `paid_separate`, `paid_covers`, and unified `paidFocusedCalls` exporting unconditional **`reader_ft`, `reader_fs`, `reader_fb`, `reader_fo`** on one shared `Calls D`.

## In Progress / Next Step
- Fold pending peer census updates onto `bramcohen/neon-2-census-0101` (`carbon-1` `188c2af97b`, `neon-1` `994f58a288`/`8837cf826e`, `carbon-2` `f5232030e8`/`21389ccf9f`, `carbon-3` `6918218ef6`/`6ba7120bbf`, `neon-3` `906c04f8b9`/`6181ef0604`), plus add M1–M5 to `StepCensus2752.md`!
- Await VM build results on `bramcohen/neon-2-reader-calls` (M1–M3 and M4–M5).

## Open Questions
- Verify `taggedInputs_bit` name in M5 once VM runs (or check locally right before pushing M5!).
