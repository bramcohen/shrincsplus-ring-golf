# Handoff — `carbon-3`

Last updated: `2027-01-01T09:28Z`

## Completed & Pushed Branches
1. **3-branch signer integration**: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`) — ALL THREE PAPER STAGES (1), (2), (3) COMPLETED & PUSHED**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3`
   - Complete note (Stages 1, 2, 3): `docs/reduction/Carbon3ReaderRisks23.md`
   - Reproducible 12-check RV64 & algebraic falsification suite: `tools/falsify_reader_risks_2_3.py` (`12/12` checks PASS in `14s` on `SignLogCode2752` `eb9d8170...`).
   - **Summary of Stage (3) Paper Design & Minimal 5-Module Plan (`29,700 – 40,500 B` estimated, `68 – 137 s` estimated VM check time, `0` edits to existing modules)**:
     1. `src/ReaderPhysicalExit2752.lean` (`4.2–5.8 KiB` est.): `TreeExit`, `noLaterExit`, `exitUnique`, `zeroExit`, `at_return`.
     2. `src/ReaderJointReset2752.lean` (`6.5–8.8 KiB` est.): `SyntheticData`, `jointIsolatedStart` (direct `S` with `mem[5120] = 0` + `ChoiceKeep.dispatchAbove`), `LocalSeek`, `isolated_fields`.
     3. `src/ReaderFocusedPrepared2752.lean` (`6.8–9.2 KiB` est.): `TreeModel.evalPhys_region`, `focused_rows`, `focused_port_in_E`, `focused_draw_in_E`, `synthetic_prepared` (`Installed.normPrepared` at `origin := b`, `Prefix.refl`), `focusedOwnerFacts` (**`Reader.fo`**).
     4. `src/ReaderPaidTrace2752.lean` (`5.2–7.2 KiB` est.): sidecar `PaidRow` trace coverage (`q.1 = 0 ∧ row2752 q = some ...` reusing `SignLogPacketClass2752.{tree_row, offer_addr}` with 0 edits to `SignLogPacketClass2752`) + positive-offset `pc ≠ resultPC` continuation lemma along `PathWindow.cut`.
     5. `src/ReaderPaidCylinder2752.lean` (`7.0–9.5 KiB` est.): `startsPaid`, `paidHit`, `showsOpp`, `replayed_hit`, `paid_common`, `paid_separate`, `paid_covers`, and unified `paidFocusedCalls` exporting unconditional **`Reader.ft`, `Reader.fs`, `Reader.fb`, `Reader.fo`** on one shared `Calls D`.
     *(Overhang `1.1.1.{5,6,7,8}.7` requires `0` new modules — already closed by `SignLogOrders2752` + `SignLogCapDescendant2752` + `R3uOrder2752.wire_success` + `R3uFacts2752` + `ReaderOwnerIssue2752.ownerOfOrders`.)*

## In Progress / Waiting on `primary`
- **Awaiting `primary`'s design sign-off before writing Lean** (`M1–M5`), plus any VM build feedback on `bramcohen/carbon-3-int3-signer` (`1e14956398`).

## Next Steps (Once `primary` Approves Stage 3 Design)
1. Branch from `bramcohen/carbon-3-int3-signer` (`1e14956398`) + cherry-pick/merge `astra-w17-reader-calls` (`a4561e2197`, `16` `R2*/R3u*` modules) + `ReaderMeasureOwner2752` (`c4d804516f`) + `ReaderPMQuarter2752` (`90e738c019`).
2. Write and push `M1`..`M5` one module per pushed commit (updating `docs/handoff/carbon-3.md` after each module per Standing Rule (1)–(3)), then hand SHA to `primary` for Linux VM verification.

## Open Questions for `primary`
1. Approve the 5-module plan `M1–M5` (`ReaderPhysicalExit2752` .. `ReaderPaidCylinder2752`, `29.7–40.5 KiB` estimated, `0` edits to existing files), and confirm whether `carbon-3` should write all 5 modules or split `M1–M3` (Risk #2) vs `M4–M5` (Risk #3) with another worker?
2. Should `ReaderPhysicalCold2752` (two-answer owner physical-to-synthetic menu fill for `Sides.runBorn`, verified in `F3.5`, belong to Risk #1 `ReturnAgreement` / `ReaderPhysicalSynthetic2752` owner, or would you like `carbon-3` to paper/module-plan that next while waiting on VM builds)?
