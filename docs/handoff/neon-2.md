# Handoff: `neon-2` (`bramcohen/neon-2-reader-calls`)

## Done
- **Base merge (`5477dc24cd`)**: Merged `astra-w17-reader-calls` (`a4561e2197`, keeping `1e14956398` on all `SignLog*`/`HT3*` files) + 8-module `ReaderMeasure*`/`ReaderPM*` closure from `astra-w21-measure` (`c4d804516f`) onto `bramcohen/carbon-3-int3-signer` (`1e14956398`). Verified 0 unresolved imports across all 35 added modules.
- **M1 (`src/ReaderPhysicalExit2752.lean`, `7a1f66a48e`)**: Exports `TreeExit`, `zeroExit`, `cut_eq_ownerStop`, `prefix_unique`, `prefix_drop`, `noLaterExit`, `exitUnique`, `at_return` (`1.1.1.8.8.4.5`). Probe: `ReaderPhysicalExit2752`.
- **M2 (`src/ReaderJointReset2752.lean`)**: Exports `SyntheticData`, `PostSeek`, `jointIsolatedStart`, `focusedEntry`, `focusedEntry_spec` (`1.1.1.8.8.4.3.2–4`, draw-independent post-seek entry `b` reusing `ReaderOwnerStart2752`). Probe: `ReaderJointReset2752`.

## In Progress / Next Step
- **M3 (`src/ReaderFocusedPrepared2752.lean`)**: `TreeModel.evalPhys_region`, `focused_rows`, `focused_port_in_E`, `focused_draw_in_E`, `synthetic_prepared`, `focusedOwnerFacts` (`1.1.1.8.8.1–4` → **`Reader.fo`**).
- Then **M4 (`src/ReaderPaidTrace2752.lean`)**, **M5 (`src/ReaderPaidCylinder2752.lean`)**.

## Open Questions
- None; awaiting VM checks of M1 (`ReaderPhysicalExit2752`) and M2 (`ReaderJointReset2752`).
