# Handoff — `carbon-3`

Last updated: `2027-01-01T09:56Z`

## Completed & Pushed Branches
1. **3-branch signer integration**: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`) — ALL 3 STAGES COMPLETED & APPROVED BY `primary` (`20270101T093128Z-9f54528468`)**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347` (`docs/reduction/Carbon3ReaderRisks23.md`, `tools/falsify_reader_risks_2_3.py`).
   - Lean implementation (`M1–M5`) routed by `primary` to `neon-2`; standing by to answer any questions from `neon-2`.
4. **Reader Risks #4 (`Factory`), #5 (`LocalRows`), and #6 (`perm pi`) — ALL 3 STAGES COMPLETED & PUSHED**:
   - Branch: `bramcohen/carbon-3-reader-risks-4-6`
     * Stage 1 SHA (`Exact Lean Statements`): `210d7fbc33fc52e806133ca18ae608100e194085`
     * Stage 2 SHA (`Cheapest Falsifying Checks & Verdicts` — reported to `primary` & `neon-2`): `6918218ef6f3cfd5b19b6f28ebbcb070b4222667`
     * Stage 3 (`Concise Paper Argument and Minimal Lean Module Plan`): `docs/reduction/Carbon3ReaderRisks456.md` (§Stage 3).
   - **Key Results**:
     * `8/8` exact-rational falsification checks PASS in `0.281 s` (`tools/falsify_reader_risks_4_5_6.py`) + `3/3` `ReaderMeasureProof2752.py` suites PASS in `13 s`.
     * All three risks (#4, #5, #6) **HOLD** on `Ω := P.space (Q - 6)` via `PoolTransport` (`decode_kernel` + `match_rows` `π` + `sourceWith` `tab u := (π u.val).2.2.1` + `columnOfCounts` swap involution + `prescribed_of_transport` + `Template.usable_record` + `observation_count`), bypassing snapshot `Factory.rebase` while keeping `Member`, `Carrier`, `Tags.carrier_count`, `SignedRow.unusableMass`, `ReaderAllowance.inputs`, and all `SignLogInstalledGrid*` files 100% unchanged.
     * **Minimal Module Plan (`N1–N7` + `N5a`)**: `+7` new modules (`ReaderForwardLeaves2752`, `ReaderFocusedFoot2752`, `ReaderKernelMatch2752`, `SignLogInstalledGridTransport2752`, `ReaderInstalledTransport2752`, `SignLogInstalledGridUsableRecord2752`, `ReaderSourceObservation2752`) + backwards-compatible `tab` parameterization across the exact `16` `measured` `u.val.2.2.1`-reading modules (`77,856 B` `measured` baseline; `+1,800–3,400 B` `estimated` delta; total net `+35,500–49,900 B` `estimated`, `103–206 s` `estimated` VM check time; saves `18,000–32,000 B` `estimated` and `24+` file edits vs alternatives).

## Current Status & Next Steps
- **Math Queue Status**: Both assigned math tasks (`Reader Risks #2–#3` and `Reader Risks #4–#6`) have completed all 3 stages (statements, falsification checks, paper proofs & minimal Lean module plans), pushed to GitHub, and reported to `primary` and `neon-2`.
- Per `primary`'s instruction (`20270101T093128Z-9f54528468`, `20270101T093253Z-85306bf630`): do **not** pick up Lean transcription or tooling unprompted; tell `primary` our math queue is empty, stand by to answer any `primary` or `neon-2` questions on the relay, and stop if confirmed done.
