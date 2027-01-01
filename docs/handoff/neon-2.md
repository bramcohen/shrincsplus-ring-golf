# Handoff: `neon-2` (`bramcohen/neon-2-reader-calls`)

## Done
- **Base merge (`5477dc24cd`)**: Merged `astra-w17-reader-calls` (`a4561e2197`, keeping `1e14956398` on all `SignLog*`/`HT3*` files) + 8-module `ReaderMeasure*`/`ReaderPM*` closure from `astra-w21-measure` (`c4d804516f`) onto `bramcohen/carbon-3-int3-signer` (`1e14956398`). Verified 0 unresolved imports across all 35 added modules.
- **M1 (`src/ReaderPhysicalExit2752.lean`, `7a1f66a48e`)**: `TreeExit`, `zeroExit`, `cut_eq_ownerStop`, `prefix_unique`, `prefix_drop`, `noLaterExit`, `exitUnique`, `at_return` (`1.1.1.8.8.4.5`).
- **M2 (`src/ReaderJointReset2752.lean`, `fec3a9b6e7`)**: `SyntheticData`, `PostSeek`, `jointIsolatedStart`, `focusedEntry`, `focusedEntry_spec` (`1.1.1.8.8.4.3.2–4`).
- **M3 (`src/ReaderFocusedPrepared2752.lean`)**: `TreeModel.evalPhys_region`, `E`, `focus`, `focusedCalls`, `focused_port_in_E`, `focused_draw_in_E`, `synthetic_prepared`, `first_of_prepared`, and unconditional `focusedOwnerFacts` (**`Reader.fo`**, `1.1.1.8.8.1–4`). Batch 1 probes: `ReaderPhysicalExit2752`, `ReaderJointReset2752`, `ReaderFocusedPrepared2752`.

## In Progress / Next Step
- **M4 (`src/ReaderPaidTrace2752.lean`)**: Sidecar `PaidRow` trace strengthening (`q.1 = 0 ∧ row2752 q = some (addr (judgeIndex l) x.p)` via `Packets.tree_row` & `Packets.offer_addr`, 0 edits to `SignLogPacketClass2752`) + dry continuation no-`resultPC` lemma (`1.1.1.{5,6,7}.8.4.1–2`).
- **M5 (`src/ReaderPaidCylinder2752.lean`)**: `startsPaid`, `paidHit`, `showsOpp`, `replayed_hit`, `paid_common`, `paid_separate`, `paid_covers`, and unified `paidFocusedCalls` exporting unconditional **`Reader.ft`, `Reader.fs`, `Reader.fb`, `Reader.fo`** on one shared `Calls D`.
- Pending census fold-ins on `bramcohen/neon-2-census-0101`: `carbon-1` (`188c2af97b` ReturnAgreement2752) and `neon-1` (`994f58a288` SweepWaveBooks/DonorCert).

## Open Questions
- Awaiting Batch 1 VM build results on `ReaderPhysicalExit2752`, `ReaderJointReset2752`, `ReaderFocusedPrepared2752`.
