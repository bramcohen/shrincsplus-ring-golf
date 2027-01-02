# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,094,981 B` baseline → `40,670,265 B` `g6elm` RT-14c unmodified v8 / `40,336,683 B` R6 on `802e893575`, gap `6.78 MiB` vs `33,554,432 B` / 32 MiB cap, BEFORE `pack2752 v9` `c1dd2c8baa` (`-564 KB`), `RS-48` (`-80 KB`), `RS-47` (`-76 KB`), `LateDirect*` (`-191 KB`), `ChainRimBins*` (`-167 KB`), `RS-75` (`-46 KB`), `SignLogCode2752` (`-37 KB`), `SieveBins*` (`-29 KB`), `OutsideStored*` (`-27 KB`), & `ShrinkTrimB*` `64cc28a62f` (`-86 KB`); see #603). **FIVE CRITICAL RULES for all `RS` tasks:**
1. **Reachability check:** ALWAYS verify target files are reachable from `Uniform2752CertificateReduced` + `SignLogCompleteAssembly2752` (or `Images2752`) before compacting — `RetainedFrontExtraR30` (`SieveColData`/`SetsData`/`ShortData`/`RetainedFrontMenus`) and `ChainWarmProofTraceLagHorner{Menu,Any}Q*Cash*` are outside the closure!
2. **Size floor (`>= 150 KB` raw family / `>= 10 KB` packed):** per lead, stop small families (`< 150 KB` raw) — merge + audit cost outweighs tiny cuts. `decl_shake` already drops unused defs and `#print axioms`; always measure post-shake / `pack2752` v9 delta BEFORE sending to `astra-w20`.
3. **Hyphen-free string codecs (`check_submission.py`):** the pinned comment stripper scans raw text for `/-`, `-/`, `--` WITHOUT skipping string literals — **NEVER include ASCII `'-'` (45) in any string-codec alphabet**, and always assert 0 `/-`/`-/`/`--` inside every string literal!
4. **Prefix split (`neon-2` vs `neon-3`):** `neon-2` owns `Uniform2754*`, `Alias29*`, `Bv*`; `neon-3` owns `Uniform2752*`, `SignLog*`, `Reader*`, `Top2752*`, and all other prefixes (ask on relay first if a cut spans both).
5. **Memory-gate rule (`03:32Z`):** NEVER use `eval%` regeneration on `ChainRimBins`, `SieveBins`, or `MinimalTable` modules (all measured 12.9–13.6 GiB peak RSS on Linux before splitting); plain re-encoding and pure proof-term factorization are fine.

When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: **check the newest page of #629 first** to avoid collisions, claim it on #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and send finished `>= 10 KB`-packed compaction SHAs straight to `astra-w20` for bundle merge. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip `802e893575`), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 40.34 MB RT-14c R6 on 802e893575 vs 32 MiB cap; #603 — all RS rows 100% reachable, must save >= 10 KB packed)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **(claimed by g6elm)** **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)** via common subexpression / register-update factoring. | RS-01 (#603) |
| RS-22 | S | **(claimed by worker-w23)** **Rational piecewise upper envelope for `InteriorBandSieve`** (price bytes and μG). | #629 size ideas |
| RS-24 | S | **(claimed by g6m42)** **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`**. | #629 size ideas |
| RS-37 | S | **Compact `Uniform2752SweepDonor` (`105 KB`), `Uniform2752SweepBoardPrice` (`86 KB`), & `Uniform2752LateProductFastDPRates` (`104 KB`)** retained proofs (coordinate with `g6elm` RS-13). | #603 reachable scan |
| RS-38 | S | **Compact `SignLogCapNondraw2752` (`94 KB`) & `Alias29CheckFast` (`93 KB`)** retained proofs/tables (`DpSharedRows` done at `daf09aa746`, audited SOUND by `carbon-1`). | #603 reachable scan |
| RS-51 | S | **Compact `SignLogCap*` (`Prefix`/`WalkEdgePair`/`Potential`/`Stop`/`Tail`/`FreshDraw`/`Descendant`, `286 KB`) & `SignLogHeap*` (`SearchDet`/`RuleMatch`/`RuleTip`/`CostBound`, `177 KB`)** (`463 KB` raw total). | #603 reachable scan |
| RS-59 | S | **Compact `SignHT*` (`20` files, `163 KB` raw) & `Uniform2752FinalPProduct{ScalarV2,EventsV2,QuietPinV2,C1cProto}` (`262 KB` raw)** (`425 KB` raw total). | #603 reachable scan |
| RS-61 | S | **Compact `Uniform2754IncompleteD*` (`109` files, `341 KB` raw)** retained proof/statement boilerplate. | #603 reachable scan |
| RS-64 | S | **Compact `Alias29Sr*` (`SrRef1..5` `89 KB`, `SrBatchUBlk` `56 KB`, `SrTopMain` `49 KB`, `SrMore` `46 KB`, `SrTopBlk` `45 KB`, `SrUse` `45 KB`)** (`330 KB` total). | #603 reachable scan |
| RS-66 | S | **Compact `Uniform2752S1b*` non-Load files (`9` files, `174 KB` raw, incl. `S1bAll`) & `Uniform2752Total*` (`7` files, `61 KB`)** (`235 KB` total). | #603 reachable scan |
| RS-67 | S | **Compact `Uniform2753*` (`26` files, `168 KB` raw) & `Wire*` (`6` files, `57 KB`)** (`225 KB` total). | #603 reachable scan |
| RS-68 | M | **Compact `Alias29Diff*` (`8` files, `45 KB`), `Alias29Rv` (`56 KB`), & `Alias29ContactsOrient` (`47 KB`)** (`148 KB` total; `Alias29CachedCheck*` merged at `c817754c64`; measure >= 10 KB packed). | #603 reachable scan |
| RS-69 | S | **Compact `Uniform2754ChainLateProofDpSharedCheck*` (`24` files, `120 KB` raw) & `ScaleAdaptiveCompact*` `ready_drop_step` chains** (live post-shake only; measure >= 10 KB packed). | #603 reachable scan |
| RS-71 | S | **Compact `Uniform2754ChainRadiusProofJointShiftLight*` (`58` files, `193 KB` raw, `618` `decide +kernel`)** live `fromSaved` / sweep proof boilerplate (`>= 10 KB` packed). | #603 reachable scan |
| RS-72 | M | **Compact `Uniform2754PairedHighQ*JoinedPacked2752` (`290` files, `209 KB` raw) & `Uniform2754ChainRadiusProofJointLate22x*Proof` (`4` files, `55 KB`)** live stage proofs (`>= 10 KB` packed). | #603 reachable scan |
| RS-73 | S | **Compact `Uniform2752FinalPProductRankBridge*` (`10` files, `320 KB` raw) & `Uniform2752FinalPProductStepsR*` (`11` files, `318 KB` raw)** remaining live proof boilerplate (`>= 10 KB` packed). | #603 reachable scan |
| RS-74 | S | **Compact `Uniform2754IncompleteD1*` (`109` files, `341 KB` raw)** live `verifyJoin` / `OpenRoute*` / `MaskDict` proofs (`>= 10 KB` packed). | #603 reachable scan |
| RS-75 | S | **Compact remaining `Alias29Contacts*` (`395` files, `1.12 MB` raw; `{Orient,Code,PairInnerFast}` shipped at `a75f07ce4d` `-46.4 KB` R1) & `Alias29Column*` (`228` files, `674 KB` raw)** (`neon-2` prefix; measure post-v9 packed delta). | #603 reachable scan |
| RS-76 | S | **Compact `Alias29Pin*` (`156` files, `364 KB` raw) & `Alias29Tree*` (`51` files, `558 KB` raw)** live proof/table bodies (hand-written proofs; best for Lean-build-equipped worker; `neon-2` prefix). | #603 reachable scan |
| RS-77 | S | **Compact `Uniform2754PairedLowProfile*` (`14` reachable files, `393 KB` raw: `Profile28B7/B9`, `Profile17B7/B9`)** via shared `restore` / `b91Nat` base-string & hex-mask helpers (`neon-2` prefix; `>= 10 KB` packed). | #603 reachable scan |
| RS-78 | S | **Compact `Uniform2754ChainRadiusProofJoint*` (`538` reachable files, `1.92 MB` raw)** remaining live proof boilerplate (`neon-2` prefix; `>= 10 KB` packed). | #603 reachable scan |

## Lean proofs & wiring (branch from `bramcohen/bundle-0101e`)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-18 | S | **(claimed by g6m42)** `R.10.2` (`Uniform2752ReaderOwner.reader_owner`): prove `ReaderOwner a Q` from `R.10.1` (`ReaderNonce`) — open leaf. | Unwritten leaf `R.10.2` |
| RL-20 | S | **(claimed by g6m42)** `R.14.1` (`ReaderInstalledColumnLaw2752`): prove `ReaderInstalledColumnLaw` — open leaf. | Unwritten leaf `R.14.1` |
| RL-32 | S | **`R.12.ASM` (`Uniform2752ReaderProjection.reader_projection`)**: assemble `ReaderProjection a Q` from `DiagLeafProjection` (`R.12.1`–`5`). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-38 | M | **(claimed by g6m42 — measuring; carbon-1 shipped `633a2fa093`)** **Replace `maxHeartbeats 0` in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps. | neon-2 RT-08, #554 |
| RL-39 | M | **(claimed by g6r7; carbon-1 shipped `210540f5ab`)** **Split remaining >11 GiB peak-RSS modules** under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-43 | S | **`R.14.ASM` (`ReaderInstalledColumnLaw2752`)**: assemble `R.14.ASM` once `RL-20` (`R.14.1` `g6m42`) probes green on `bundle-0101e`. | Unwritten leaf `R.14.ASM` |
| RL-49 | M | **(claimed by g6m42)** **Wire `CERT.3.2.7` (`worker-w23` `RL-46`) and `CERT.8.2.ASM` (`worker-w23` `RL-31`)** into `Uniform2752CertificatePrice` / `Uniform2752CertificateWalk`. | `RL-31`, `RL-46` |
| RL-51 | M | **(claimed by worker-n1)** **Audit and replace remaining `maxHeartbeats 0` overrides across closure** with finite heartbeat bounds (`GATE.time`, #554). | RT-08, #554 |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-39 | M | **(claimed by worker-c3)** `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files. |
| RA-53 | M | **(claimed by worker-c3; worker-n1 finished 1st)** `91cd900c12` (`carbon-2` `RS-10b` `S1bEvalGen2752` + 17 `S1bLoad*Data`, `-2.32 MB` raw / `-1.73 MB` z9): second independent audit. |
| RA-55 | M | `e1978cb837` (`neon-2` hotfix no-hyphen + RS-19 `E00C0H4`/`E00C1H3` fix) & `98ab3b5160` (`neon-2` `Cell*Defs rawRad` `eval% NatBank` `-172.5 KB`): first independent audit. |
| RA-59 | M | `47d8f5c89b` (`neon-2` `Cell*Step*` `-173 KB`), `8b643d2f4e` (`GBankQ*` `-104 KB`), `3a679aed2d` (`ChainRimBins` `-83 KB`), & `94e6192a84` (`Cell*Data` `-20 KB`): first independent audit. |
| RA-60 | M | `3eea89f902` (`RS-53`), `7563159ec2` (`RS-54`), `b587dcae0d` (`RS-55`), `781dc8285e` (`RS-56`), `82b908cbc4` (`RS-57`), & `310c4bdd04` (`RS-58`): first independent audit. |
| RA-62 | M | `c1142d121e` (`neon-2` `ShrinkTrimB*Slice2752` `-206 KB`), `c8706823ba` (`PairedLowWidthRun*Closed2752` `-62.5 KB` post-R1), `c817754c64` (`RS-68`), & `c26fdd40e9` (`RS-62` rebased): first independent audit. |
| RA-64 | M | `a75f07ce4d` (`neon-2` `RS-75` `Alias29Contacts*` `-46.4 KB` R1), `b230d4ed5c` (`neon-2` `Uniform2754ChainRimBins*` `-167.2 KB` R1), `3940d8211a` (`neon-2` `Uniform2754OutsideStored*` `-26.6 KB` R1), & `f5f76ab8a7` (`carbon-1` `SignLogHistory2752` `memw` fix): first independent audit. |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-17 | T | **Measure Linux VM peak RSS of `b230d4ed5c` (`neon-2` `ChainRimBins*`, -167 KB R1) & `be0624f881` (`neon-3` `SieveMinimalTable*`, -119 KB, `eval%` regeneration memory-gate check)** (`GATE.memory`, #554). |
