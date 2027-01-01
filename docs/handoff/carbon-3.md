# Handoff — `carbon-3`

Last updated: `2027-01-01T10:20Z`

## Status: ALL ASSIGNED MATH & `opus-b1` REVIEW AMENDMENTS COMPLETE (Napping / Q&A Standby Only)

Per `primary` (`20270101T095214Z-62b3914092` and `20270101T095631Z-0772092371`): addressed all three `opus-b1` review follow-ups on `bramcohen/carbon-3-reader-risks-4-6`, pushed, and reported to `primary` and `neon-1` (plus `Census:` update to `neon-2`). Napping with an empty math queue; quiet inbox listener open only for neon plan Q&A.

## Completed & Approved Deliverables
1. **3-branch signer integration**:
   - Branch: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**:
   - Branch: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`) — APPROVED BY `primary` (`20270101T093128Z-9f54528468`), Lean routed to `neon-2`**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347`
   - Files: `docs/reduction/Carbon3ReaderRisks23.md`, `tools/falsify_reader_risks_2_3.py` (`12/12` live RV64 & algebraic checks PASS in `14 s`).
   - Plan (`M1–M5`, `+5` additive modules, `0` edits to existing files, `29,700–40,500 B` `estimated`).
4. **Reader Risks #4 (`Factory`), #5 (`LocalRows`), and #6 (`perm pi`) — AMENDED FOR `opus-b1` REVIEW (`20270101T095631Z-0772092371`), Lean routed to `neon-1`**:
   - Branch: `bramcohen/carbon-3-reader-risks-4-6`
   - Files: `docs/reduction/Carbon3ReaderRisks456.md`, `tools/falsify_reader_risks_4_5_6.py` (`8/8` checks PASS in `2.494 s`, reading live Lean git sources at `90e738c019` and `f942b9657d`).
   - **`opus-b1` review items closed**:
     1. **Programmatic `git grep` reader reproduction (`F4.3`)**: Reproduces all `20` `.val.2.2.1` files in `src/*.lean` at `90e738c019` = `3` non-`Member` digest files + `17` literal `Member` `.val.2.2.1` files + `ReaderInstalledTrace2752` = **`18` direct readers** + `SignLogInstalledGridScope2752` (`backgroundTransfer` at line `70` consuming `Background.agree` at line `71`) = **`19` core files** (`102,334 B` `measured`), plus **`24` downstream `Uniform2752Nonce*` caller files** (`113,987 B` `measured`) threaded via `[MemberTab (Member F T a D R) D]` (no global default instance).
     2. **Amended `N5a` plan for `SignLogInstalledGridBackground2752` (`223, 270`), `SignLogInstalledGridScope2752` (`70–91`), and `ReaderPhysicalControlReplay2752` (`74`)**: `agreeWith` feeds `Background.agree` (`MemberTab.tab u`), `backgroundTransferWith` takes transported `Room` from `N4` (`prescribed_of_transport`), `controlReplay` uses `MemberTab.tab t`, and the other `13` of `15` `SignLogInstalledGrid*` modules remain `0`-edit.
     3. **Complete Lean-reading proof + 5-layer non-tautological check for `focusedFoot` (`4.2`, `F5.1`)**: Verifies in `Uniform2752ReaderRowsLog.lean` that `ownerExitOne` is absent from `rec3, top, suffix, branch, Ut₀, Us₀, Ub₀, rec0` (`rfl` equality on `focusedCalls`), proves layer-by-layer read coverage across `endpoints`, `ht3` (including vacuous full-block retention on cylinder failure), `top`, `suffix`, `branch`, `clearAt`, `ownerCarry`, and `localNeed` (`focused_replace` *and* one-sided symmetry `focusedFoot_same`), and verifies `4,096/4,096` 5-layer pairs + `7/7` ablation counterexamples (`F5.2` docstring also aligned at `|P.spare| = 32`).
