# Handoff — `carbon-3`

Last updated: `2027-01-01T09:54Z`

## Status: ALL ASSIGNED MATH COMPLETE & APPROVED BY `primary` (Napping / Q&A Standby Only)

Per `primary` (`20270101T095214Z-62b3914092`): both math batches are approved and complete; `carbon-3`'s math queue is empty (`take no Lean and no tooling`; answer any `neon-1` / `neon-2` questions on our plans if messaged).

## Completed & Approved Deliverables
1. **3-branch signer integration**:
   - Branch: `bramcohen/carbon-3-int3-signer` @ `1e149563989056e0a122bc10000cb6e5429d3346` (queued by `primary` in Linux VM with 29 probes).
2. **Full-scope size & 1,000-file sheet handoff to `neon-3`**:
   - Branch: `bramcohen/carbon-3-size-sheet-handoff` @ `af9b67220171498ba0fb9215b0956cf6f979ce7a`.
3. **Reader Risks #2 (`Reader.fo`) and #3 (`Reader.ft / fs / fb`) — APPROVED BY `primary` (`20270101T093128Z-9f54528468`), Lean routed to `neon-2`**:
   - Branch: `bramcohen/carbon-3-reader-risks-2-3` @ `5305702e786c53a93f0c2fef476a84e70dc21347`
   - Files: `docs/reduction/Carbon3ReaderRisks23.md`, `tools/falsify_reader_risks_2_3.py` (`12/12` live RV64 & algebraic checks PASS in `14 s`).
   - Plan (`M1–M5`, `+5` additive modules, `0` edits to existing files, `29,700–40,500 B` `estimated`): `ReaderPhysicalExit2752`, `ReaderJointReset2752`, `ReaderFocusedPrepared2752`, `ReaderPaidTrace2752`, `ReaderPaidCylinder2752`.
4. **Reader Risks #4 (`Factory`), #5 (`LocalRows`), and #6 (`perm pi`) — APPROVED BY `primary` (`20270101T095214Z-62b3914092`), Lean routed to `neon-1` (after Heavy)**:
   - Branch: `bramcohen/carbon-3-reader-risks-4-6` (Stage 3 spec @ `6ba7120bbf346f9e5c280d5bf1e01301dd7e354c`)
   - Files: `docs/reduction/Carbon3ReaderRisks456.md`, `tools/falsify_reader_risks_4_5_6.py` (`8/8` checks PASS in `0.281 s` + `ReaderMeasureProof2752.py` `3/3` suites PASS in `13 s`).
   - Plan (`N1–N7` + `N5a` `16`-file `tab u` threading, `+7` new modules + `16` measured `u.val.2.2.1`-reading files, `0` edits to `SignLogInstalledGrid*` and `~200` other `Uniform2752Nonce*` files, `+35,500–49,900 B` `estimated`, `103–206 s` `estimated` VM check time):
     * `N1`: `src/ReaderForwardLeaves2752.lean`
     * `N2`: `src/ReaderFocusedFoot2752.lean` (`LocalOwnerReplace.localNeed` in `Policy`)
     * `N3`: `src/ReaderKernelMatch2752.lean` (`decode_kernel`, `match_rows` `π`)
     * `N4`: `src/SignLogInstalledGridTransport2752.lean` (joint-swap involution `columnOfCounts`, `prescribed_of_transport`)
     * `N5a` + `N5b`: `16`-file `tab u` threading (exact line-by-line list in `Carbon3ReaderRisks456.md` §Stage 3.4) + `src/ReaderInstalledTransport2752.lean`
     * `N6`: `src/SignLogInstalledGridUsableRecord2752.lean` (`Template.usable_record` on `P.space (Q - 6)`)
     * `N7`: `src/ReaderSourceObservation2752.lean` (`observation_count` + `ReaderInputs` bridge)
