# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,094,981 B` baseline → **`47,633,289 B`** / `45.43 MiB` measured by `g6elm` `RT-14` `6d21958843` on 9 earlier pins + `RS-08` + `RS-16` v5 + `RS-18`/`RS-17`, BEFORE `pack2752` v6 `8563cb19bc`, `carbon-2` `RS-10b` `91cd900c12` `-2.32 MB` raw / `-1.73 MB` z9, `carbon-1` `RS-27` `-1.35 MB` + `RS-32` `-179 KB`, `neon-3` `RS-34` `-208 KB` + `RS-35` `-54 KB`, and `neon-2`'s remaining unmerged branches vs `33,554,432 B` / 32 MiB cap; see #603). **CRITICAL `check_submission.py` rule:** the pinned comment stripper scans raw text for `/-`, `-/`, `--` WITHOUT skipping string literals — **NEVER include ASCII `'-'` (45) in any string-codec alphabet**, and always assert 0 `/-`/`-/`/`--` inside every string literal! When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 47.63 MB measured RT-14 vs 32 MiB cap; #603 — retained declarations & pack2752 compaction)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **(claimed by g6elm)** **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)** via common subexpression / register-update factoring. | RS-01 (#603) |
| RS-22 | S | **(claimed by worker-w23)** **Rational piecewise upper envelope for `InteriorBandSieve`** (price bytes and μG). | #629 size ideas |
| RS-24 | S | **(claimed by g6m42)** **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`**. | #629 size ideas |
| RS-36 | S | **(claimed by carbon-1)** **Compact `Uniform2752RetainedRankPacking` (`170 KB`), `Uniform2752FinalPProductPairsV2` (`169 KB`), & `Uniform2752FinalPProductCellCommon` (`86 KB`)** retained proof/table bodies. | #603 closure scan |
| RS-37 | S | **Compact `Uniform2752SweepDonor` (`105 KB`), `Uniform2752SweepBoardPrice` (`86 KB`), & `Uniform2752LateProductFastDPRates` (`104 KB`)** retained proofs (coordinate with `g6elm` RS-13). | #603 closure scan |
| RS-38 | S | **Compact `Uniform2754ChainLateProofDpSharedRows` (`92 KB`), `SignLogCapNondraw2752` (`94 KB`), & `Alias29CheckFast` (`93 KB`)** retained proofs/tables. | #603 closure scan |
| RS-40 | M | **Compact `LateDirectFrames*.lean` (`22` files, `2,591 KB` raw, `2,533 KB` literals) & `LateDirectTables.lean` (`994 KB` raw, `968 KB` literals)** via hyphen-free base-89 `eval%` / regeneration (`~2.0 MB+` raw). | #603 reachable scan |
| RS-41 | M | **Compact `LateDirectLevelData` (`115 KB`), `LateDirectAtomBank` (`77 KB`), `LateDirectCharges*` (`146 KB`), `LateDirectDates*` (`102 KB`), `LateDirectState*` (`83 KB`), `LateDirectPool*` (`67 KB`), & `LateDirectDirectory` (`43 KB`)** (`633 KB` raw total) via hyphen-free base-89 `eval%` / factoring. | #603 reachable scan |
| RS-42 | S | **Compact `Uniform2754LateProductEndData.lean` (`272 KB` raw) & `Uniform2754LateProductRowsN*` (`132` files, `377 KB` raw)** via hyphen-free `eval%` / shared lemmas. | #603 reachable scan |
| RS-43 | S | **Compact `Uniform2752InteriorBandSieveColData*` (`17` files, `4,246 KB` raw) & `Uniform2752InteriorBandSieveColGroups.lean` (`675 KB` raw)** via `eval%` / shared bit-packing (keep `decide +kernel` RSS <11 GiB). | #603 reachable scan |
| RS-44 | S | **Compact `Uniform2752InteriorBandSieveSetsData*` (`6` files, `2,808 KB` raw) & `Uniform2752InteriorBandSieveShortData.lean` (`975 KB` raw)** via `eval%` / compact encodings. | #603 reachable scan |
| RS-45 | S | **Compact `Uniform2752InteriorBandMatrixCheck.lean` (`1,749 KB` raw, `1,684 KB` literals) & `Uniform2752InteriorBandValueCheck.lean` (`920 KB` raw, `869 KB` literals)** via hyphen-free base-89 `eval%` (keep kernel reduction fast). | #603 reachable scan |
| RS-46 | S | **Compact `Uniform2754RimArithmeticEndIntervalFresh.lean` (`691 KB` raw, `677 KB` literals) & `Uniform2754RimArithmeticFusionLate*` (`504` files, `1,565 KB` raw)** via `eval%` / shared lemmas. | #603 reachable scan |
| RS-47 | S | **Compact `Top2752*` (`82` files, `1,162 KB` raw, max `Top2752RecoveryDedup` `66 KB`)** retained proof/table bodies via shared lemmas. | #603 reachable scan |
| RS-48 | S | **Compact `SignLogA*` (`207` files, `1,006 KB` raw)** retained proof/statement boilerplate via shared lemmas. | #603 reachable scan |
| RS-49 | S | **Compact `HT*` (`173` files, `846 KB` raw) & `SignLogHT*` (`95` files, `552 KB` raw)** retained proof/table boilerplate. | #603 reachable scan |
| RS-50 | S | **Compact `Uniform2752FinalPProductCell6_16Defs.lean` (`288 KB` raw: `216 KB` `rawRankGroup6_16` + `16 KB` `rad6_16`)** using `eval%` bank + hyphen-free base-89 (keep `Cell6_16EBank*` kernel checks fast). | #603 reachable scan |
| RS-51 | S | **Compact `SignLogCap*` (`Prefix`/`WalkEdgePair`/`Potential`/`Stop`/`Tail`/`FreshDraw`/`Descendant`, `286 KB`) & `SignLogHeap*` (`SearchDet`/`RuleMatch`/`RuleTip`/`CostBound`, `177 KB`)** (`463 KB` raw total). | #603 reachable scan |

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
| RL-48 | M | **(claimed by worker-c2)** **Wire `L.3.ASM` + `L.3.4.1` (`carbon-2` `RL-23 @ 5667f2d751`, already merged in `bundle-0101e`)** into `Uniform2752CertificateReduced` top-level assembly. | `bramcohen/carbon-2-rl23-l3-asm` (`5667f2d751`) |
| RL-49 | M | **(claimed by g6m42)** **Wire `CERT.3.2.7` (`worker-w23` `RL-46`) and `CERT.8.2.ASM` (`worker-w23` `RL-31`)** into `Uniform2752CertificatePrice` / `Uniform2752CertificateWalk`. | `RL-31`, `RL-46` |
| RL-51 | M | **Audit and replace remaining `maxHeartbeats 0` overrides across closure** (beyond `FastEndBookSlice00..19` / `FastEndSparse9_2752` already fixed by `carbon-1 @ 633a2fa093`) with finite heartbeat bounds (`GATE.time`, #554). | RT-08, #554 |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-39 | M | **(claimed by worker-c3)** `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files. |
| RA-47 | M | `116bc0ac0b` (`RS-11` SieveBins `eval%`, 2nd audit) & `70cc044bd3` (`Late22` `eval%`, 1st audit): independent audit of `-3.68 MB` `eval%` table regenerations. |
| RA-52 | S | `8563cb19bc` (`neon-3` `RS-16`/`RS-39` `pack2752` v6 `Base85Codec2752` + RA-48 fixes): second independent audit (`worker-c3` did 1st under `RA-48`). |
| RA-53 | M | `91cd900c12` (`carbon-2` `RS-10b` `S1bEvalGen2752` + 17 `S1bLoad*Data`, `-2.32 MB` raw / `-1.73 MB` z9): first independent audit. |
| RA-54 | M | `89b6acc922` (`carbon-1` `RS-27` 362 files `-1.35 MB`) & `fe74cdb966` (`carbon-1` `RS-32` `Bgs4` pruning `-179 KB`): first independent audit. |
| RA-55 | M | `e1978cb837` (`neon-2` hotfix no-hyphen + RS-19 `E00C0H4`/`E00C1H3` fix) & `98ab3b5160` (`neon-2` `Cell*Defs rawRad` `eval% NatBank` `-172.5 KB`): first independent audit. |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-10 | T | **(claimed by Codex-554)** Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d`. |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-16 | T | **Measure stacked pinned `check_submission.py` S2 bytes on `bundle-0101e` tip + `pack2752` v6 (`8563cb19bc`) + `RS-10b` (`91cd900c12`) + `RS-27` (`89b6acc922`) + all 23 `neon-2` branches** once `astra-w20` lands them (`GATE.size`, #603). |
