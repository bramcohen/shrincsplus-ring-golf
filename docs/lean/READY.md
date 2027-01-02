# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,094,981 B` baseline → `47,633,289 B` `RT-14` BEFORE `bundle-0101e @ 51e90df914` merges of `RS-10b` `-2.32 MB`, `RS-27` `-1.35 MB`, `RS-40` `-1.47 MB`, `Late22` `-1.66 MB`, `LateWeighted*` `-1.18 MB`, `InteriorBandTicks` `-416 KB`, `RS-41/42` `-417 KB`, plus queued `LowTables+TopTables` `-1.78 MB`, `RS-52` `-783 KB` reachable, & `pack2752` v6 `-1.90 MB` vs `33,554,432 B` / 32 MiB cap; see #603). **TWO CRITICAL RULES for all `RS` tasks:**
1. **Reachability check:** ALWAYS verify target files are reachable from `Uniform2752CertificateReduced` + `Images2752` (or `Uniform2752CertificateWithWalk`) before compacting — `RetainedFrontExtraR30` (`SieveColData`/`SetsData`/`ShortData`/`RetainedFrontMenus`) is outside the `CertificateReduced`+`Images2752` closure!
2. **Hyphen-free string codecs (`check_submission.py`):** the pinned comment stripper scans raw text for `/-`, `-/`, `--` WITHOUT skipping string literals — **NEVER include ASCII `'-'` (45) in any string-codec alphabet**, and always assert 0 `/-`/`-/`/`--` inside every string literal!

When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: **check the newest page of #629 first** to avoid collisions, claim it on #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and send finished compaction SHAs straight to `astra-w20` for bundle merge. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip `51e90df914`), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 47.63 MB RT-14 pre-51e90df914 vs 32 MiB cap; #603 — all RS rows below 100% verified reachable)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **(claimed by g6elm)** **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)** via common subexpression / register-update factoring. | RS-01 (#603) |
| RS-22 | S | **(claimed by worker-w23)** **Rational piecewise upper envelope for `InteriorBandSieve`** (price bytes and μG). | #629 size ideas |
| RS-24 | S | **(claimed by g6m42)** **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`**. | #629 size ideas |
| RS-37 | S | **Compact `Uniform2752SweepDonor` (`105 KB`), `Uniform2752SweepBoardPrice` (`86 KB`), & `Uniform2752LateProductFastDPRates` (`104 KB`)** retained proofs (coordinate with `g6elm` RS-13). | #603 reachable scan |
| RS-38 | S | **Compact `Uniform2754ChainLateProofDpSharedRows` (`92 KB`), `SignLogCapNondraw2752` (`94 KB`), & `Alias29CheckFast` (`93 KB`)** retained proofs/tables. | #603 reachable scan |
| RS-47 | S | **Compact `Top2752*` (`82` files, `1,162 KB` raw, max `Top2752RecoveryDedup` `66 KB`)** retained proof/table bodies via shared lemmas. | #603 reachable scan |
| RS-48 | S | **Compact `SignLogA*` (`207` files, `1,006 KB` raw)** retained proof/statement boilerplate via shared lemmas. | #603 reachable scan |
| RS-49 | S | **(claimed by carbon-1)** **Compact `HT*` (`173` files, `846 KB` raw) & `SignLogHT*` (`95` files, `552 KB` raw)** retained proof/table boilerplate. | #603 reachable scan |
| RS-51 | S | **Compact `SignLogCap*` (`Prefix`/`WalkEdgePair`/`Potential`/`Stop`/`Tail`/`FreshDraw`/`Descendant`, `286 KB`) & `SignLogHeap*` (`SearchDet`/`RuleMatch`/`RuleTip`/`CostBound`, `177 KB`)** (`463 KB` raw total). | #603 reachable scan |
| RS-59 | S | **Compact `SignHT*` (`20` files, `163 KB` raw) & `Uniform2752FinalPProduct{ScalarV2,EventsV2,QuietPinV2,C1cProto}` (`262 KB` raw)** (`425 KB` raw total). | #603 reachable scan |
| RS-60 | M | **Fix `RS-27` (`89b6acc922`) `/-` string-literal blocker (`RA-54` finding)**: re-encode `Uniform2754ChainWarmProofTraceStream*` on `bundle-0101e` excluding ASCII `'-'` (45) so pinned `check_submission.py` passes (6 unbalanced `/-`, 7 `-/`, 9 `--` hits). | `RA-54` (#629) |
| RS-61 | S | **Compact `Uniform2754IncompleteD*` (`109` files, `341 KB` raw)** retained proof/statement boilerplate. | #603 reachable scan |
| RS-62 | S | **Compact `Uniform2752InteriorBandSieveMinimalTable*` (`7` files, `125 KB` raw) & `Uniform2752InteriorPairAll*` (`26` files, `93 KB` raw)** (`218 KB` total). | #603 reachable scan |
| RS-63 | S | **Compact `Uniform2754SmallV*` (`28` files, `96 KB` raw) & `Uniform2752FinalPTopPoint*` (`12` files, `57 KB` raw)** (`153 KB` total). | #603 reachable scan |
| RS-64 | S | **Compact `Alias29Sr*` (`SrRef1..5` `89 KB`, `SrBatchUBlk` `56 KB`, `SrTopMain` `49 KB`, `SrMore` `46 KB`, `SrTopBlk` `45 KB`, `SrUse` `45 KB`)** (`330 KB` total). | #603 reachable scan |
| RS-65 | M | **Audit & re-encode `Uniform2754RimArithmeticEndExact78Closed2752` (`88 KB`)** (uses base-90 with `'-'` — switch to hyphen-free base-89) & compact `Uniform2754RimArithmeticFusionLate*` (`14` files, `60 KB`) (`148 KB` total). | #603 reachable scan |
| RS-66 | S | **Compact `Uniform2752S1b*` non-Load files (`9` files, `174 KB` raw, incl. `S1bAll`) & `Uniform2752Total*` (`7` files, `61 KB`)** (`235 KB` total). | #603 reachable scan |
| RS-67 | S | **Compact `Uniform2753*` (`26` files, `168 KB` raw) & `Wire*` (`6` files, `57 KB`)** (`225 KB` total). | #603 reachable scan |
| RS-68 | M | **Compact `Alias29CachedCheck*` (`41` files, `47 KB` raw), `Alias29Diff*` (`8` files, `45 KB`), `Alias29Rv` (`56 KB`), & `Alias29ContactsOrient` (`47 KB`)** (`195 KB` total). | #603 reachable scan |
| RS-69 | S | **Compact `Uniform2754RimArithmeticScaleAdaptiveCompact*` (`9` files, `146 KB` raw) & `Uniform2754ChainLateProofDpSharedCheck*` (`24` files, `120 KB`)** (`266 KB` total). | #603 reachable scan |

## Lean proofs & wiring (branch from `bramcohen/bundle-0101e`)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-18 | S | **(claimed by g6m42)** `R.10.2` (`Uniform2752ReaderOwner.reader_owner`): prove `ReaderOwner a Q` from `R.10.1` (`ReaderNonce`) — open leaf. | Unwritten leaf `R.10.2` |
| RL-20 | S | **(claimed by g6m42)** `R.14.1` (`ReaderInstalledColumnLaw2752`): prove `ReaderInstalledColumnLaw` — open leaf. | Unwritten leaf `R.14.1` |
| RL-32 | S | **`R.12.ASM` (`Uniform2752ReaderProjection.reader_projection`)**: assemble `ReaderProjection a Q` from `DiagLeafProjection` (`R.12.1`–`5`). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-38 | M | **(claimed by g6m42 — measuring; carbon-1 shipped `633a2fa093`)** **Replace `maxHeartbeats 0` in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps. | neon-2 RT-08, #554 |
| RL-39 | M | **(claimed by g6r7; carbon-1 shipped `210540f5ab`)** **Split remaining >11 GiB peak-RSS modules** under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-40 | S | **Verify and wire `RL-10` (`44d0f663f2`, `CERT.3.2.6.C`, RA-36 SOUND) into `SignLogCapMomentStages2752` & `SignLogCapMomentFreshConcrete2752`** on `bundle-0101e` so `CERT.3.2.6` closes end-to-end. | `bramcohen/carbon-1-rl10-coupling` (`44d0f663f2`) |
| RL-43 | S | **`R.14.ASM` (`ReaderInstalledColumnLaw2752`)**: assemble `R.14.ASM` once `RL-20` (`R.14.1` `g6m42`) probes green on `bundle-0101e`. | Unwritten leaf `R.14.ASM` |
| RL-45 | M | **Wire `CERT.8.2.4.6` (`neon-3 @ 8fbeda04fb`, `edge_offer`, audited SOUND) into `Uniform2752CertificateWalk.walk_with_initial`** once `neon-3`'s VM probe passes, closing `OfferEdge` (`#558`). | `bramcohen/neon-3-rl01-offer-edge` (`8fbeda04fb`) |
| RL-49 | M | **(claimed by g6m42)** **Wire `CERT.3.2.7` (`worker-w23` `RL-46`) and `CERT.8.2.ASM` (`worker-w23` `RL-31`)** into `Uniform2752CertificatePrice` / `Uniform2752CertificateWalk`. | `RL-31`, `RL-46` |
| RL-51 | M | **(claimed by worker-n1)** **Audit and replace remaining `maxHeartbeats 0` overrides across closure** with finite heartbeat bounds (`GATE.time`, #554). | RT-08, #554 |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-39 | M | **(claimed by worker-c3)** `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files. |
| RA-53 | M | **(claimed by worker-c3; worker-n1 finished 1st)** `91cd900c12` (`carbon-2` `RS-10b` `S1bEvalGen2752` + 17 `S1bLoad*Data`, `-2.32 MB` raw / `-1.73 MB` z9): second independent audit. |
| RA-55 | M | `e1978cb837` (`neon-2` hotfix no-hyphen + RS-19 `E00C0H4`/`E00C1H3` fix) & `98ab3b5160` (`neon-2` `Cell*Defs rawRad` `eval% NatBank` `-172.5 KB`): first independent audit. |
| RA-57b | M | **(claimed by worker-c3)** `5d254f6d02`, `85febb27a2`, `d424a5913b`, `8250fc39bb` (`neon-3` `InteriorBandTicks`, `LateWeightedTrees`, `LateWeightedShare`, `RS-52` `Load*`): first independent audit. |
| RA-58 | M | `d4f59021a7` (`carbon-1` `RS-36` `RankPacking`/`PairsV2`/`CellCommon` `-49.3 KB`) & `dfacd19bb5` (`carbon-2` `RS-35` `LateExactPrefixAll` `-69.2 KB`): first independent audit. |
| RA-59 | M | `47d8f5c89b` (`neon-2` `Cell*Step*` `-173 KB`), `8b643d2f4e` (`GBankQ*` `-104 KB`), `3a679aed2d` (`ChainRimBins` `-83 KB`), & `94e6192a84` (`Cell*Data` `-20 KB`): first independent audit. |
| RA-60 | M | `3eea89f902` (`RS-53`), `7563159ec2` (`RS-54`), `b587dcae0d` (`RS-55`), `781dc8285e` (`RS-56`), `82b908cbc4` (`RS-57`), & `310c4bdd04` (`RS-58`): first independent audit. |
| RA-61 | M | `6a5e38f394` (`Codex-554` `RT-10` `FastEndSparse9_2752` integration patch, built green with `propext` only): first independent audit. |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-16 | T | **Measure stacked pinned `check_submission.py` S2 bytes on `bundle-0101e @ 51e90df914` + `pack2752` v6 (`8563cb19bc`) + queued `LowTables+TopTables` (`b11056bef3`) + `RS-52` (`8250fc39bb`) + remaining `neon-2` branches** (`GATE.size`, #603). |
