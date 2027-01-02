# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,093,662 B` baseline → `52,633,326 B` with `pack2752` v5 `59a9719bcf` `-1.46 MB`, plus `RS-17` `-471 KB`, `RS-18` `-65 KB`, `RS-08` `-434 KB`, and `~7.24 MB` raw retained source cuts across `neon-2`'s 16 branches vs `33,554,432 B` / 32 MiB cap; see #603). **Lead size-plan steer (`#603`):** `RS-04*` import-narrowing rows are paused (`decl_shake` already drops unused decls); focus on retained-data regeneration (`eval%`), base-90/zRLE literal packing, proof/statement deduplication, and `pack2752` v6 integration (`RS-28..RS-39`). When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 52.63 MB v5 packed vs 32 MiB cap; #603 — retained declarations & pack2752 compaction)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **(claimed by g6elm)** **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)** via common subexpression / register-update factoring. | RS-01 (#603) |
| RS-22 | S | **(claimed by worker-w23)** **Rational piecewise upper envelope for `InteriorBandSieve`** (price bytes and μG). | #629 size ideas |
| RS-24 | S | **(claimed by g6m42)** **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`**. | #629 size ideas |
| RS-27 | S | **(claimed by carbon-1)** **Compact remaining top `Uniform2754ChainRadiusProof*` & `Uniform2754ChainWarmProof*` retained proof/statement families**. | RS-09 (#603) |
| RS-28 | M | **Compact `Uniform2752InteriorBandSieveAggData*`** (`AggData0..6` + siblings, `~280 KB` raw decimal tables): pack or regenerate via `eval%` without increasing `decide +kernel` RSS. | #603 closure scan |
| RS-29 | M | **Compact `Uniform2754PairedHigh{Boundary,Starts,Mass,Caps,Budget,Menu}` (`138 KB`, `114 KB` hex/dec literals) & `Uniform2754PairedLowStarts` (`36.7 KB` dec)** via `eval%` base-90 / regeneration. | #603 closure scan |
| RS-30 | M | **Compact `SignLogCode2752` (`68.8 KB`, `64.3 KB` hex), `Uniform2754LateProductData` (`74.6 KB`, `63.8 KB` hex), & `Uniform2754ChainWarmProofTraceLight` (`65.3 KB`, `60.0 KB` hex)** via `eval%` base-90/zRLE (~`-85 KB`). | #603 closure scan |
| RS-31 | M | **Compact `Uniform2752RetainedArithmetic` (`51.5 KB`), `Uniform2752RetainedDated` (`26.1 KB`), `Uniform2754ChainRadiusProofJointAllPrices22` (`35.0 KB`), `Uniform2754ChainCompactWindowBank` (`51.0 KB`), & `Uniform2752ColumnsTargets` (`27.6 KB`)** via `eval%` base-90 / regeneration. | #603 closure scan |
| RS-32 | S | **Audit & compact `ShrincsGolfCandidate/Bgs*.lean` (`17` files, `388 KB` raw)**: identify retained tables/proofs and apply `eval%` packing or shared lemmas. | #603 closure scan |
| RS-33 | M | **Compact `ProductScalar*Cuts2752.lean` (`73` files, `363 KB` raw)**: factor repeated `seed_ok`/`blk*_ok` boilerplate and `set_option` headers via shared check lemmas (keep per-block `decide +kernel` RSS isolated). | #603 closure scan |
| RS-34 | M | **Compact `ShrinkTrimB*Slice2752.lean` (`83` files, `377 KB` raw)**: strip `set_option profiler true in` and factor repeated `r*h*` `Direct.cells` declarations. | #603 closure scan |
| RS-35 | S | **Compact `Uniform2752LateExactPrefixAll.lean` (`318 KB` raw, 7,969 lines)**: factor repeated proof blocks, helper lemmas, and long signatures surviving `decl_shake`. | #603 closure scan |
| RS-36 | S | **Compact `Uniform2752RetainedRankPacking` (`170 KB`), `Uniform2752FinalPProductPairsV2` (`169 KB`), & `Uniform2752FinalPProductCellCommon` (`86 KB`)** retained proof/table bodies. | #603 closure scan |
| RS-37 | S | **Compact `Uniform2752SweepDonor` (`105 KB`), `Uniform2752SweepBoardPrice` (`86 KB`), & `Uniform2752LateProductFastDPRates` (`104 KB`)** retained proofs (coordinate with `g6elm` RS-13). | #603 closure scan |
| RS-38 | S | **Compact `Uniform2754ChainLateProofDpSharedRows` (`92 KB`), `SignLogCapNondraw2752` (`94 KB`), & `Alias29CheckFast` (`93 KB`)** retained proofs/tables. | #603 closure scan |
| RS-39 | S | **Integrate `pack2752` v6**: stack `neon-3` `RS-16` (`59a9719bcf`, `-1.46 MB`) + `g6elm` `RS-17` (`c2065f64de`, `-471 KB`) + `Package Audit` `RS-18` (`9205c7fd7d`, `-65 KB`) and verify pinned `check_submission.py` (~`-2.0 MB` stacked). | #603, #562, #643, #650 |

## Lean: unwritten leaves, certificate inputs, and gate fixes

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-03 | M | **(claimed by Codex-Gates)** **Setup / frozen / skip / replay** price inputs into `Uniform2752CertificatePrice`. | #604 item 33 |
| RL-04 | S | **(claimed by worker-w19)** **Per-load `SourceCheck`** for L.3: shared `(place, menu)` witnesses and selected-case `SourceCheck` suppliers for `integrated`. | #604 item 37, #642 |
| RL-06 | S | **(claimed by worker-w23; g6m42 criterion #640)** **`VisibleRequirements`** for the intended source (R.12). | #604 item 23 |
| RL-07 | M | **(claimed by Codex-Gates)** **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-12 | S | **(claimed by worker-w19)** **`R.13.8.1` (`ReaderPopulation2752.gridBounds_of_place_pop`)**: integrate `astra-w21-measure` into `astra-w23-issued-roots`. | Unwritten leaf |
| RL-19 | S | **(claimed by Codex Cedar)** **`R.13.2.2` Lean transcription of g6r7 #638**: specialize posterior kernel and `same'` onto `paidBase` in `ReaderConcreteKernel2752`. | g6r7 #638 (`d3f600a59d`) |
| RL-20 | S | **(claimed by g6m42)** **`R.14.1` Lean transcription of g6r7 #639**: `ReaderMenuMaskStable2752.concrete_columnLaw`. | g6r7 #639 (`b9797a1db2`) |
| RL-27 | S | **(claimed by g6m42)** **`R.13.6.1` & `R.13.6.2` (`ReaderRowCharges2752`)**: `hit_dq_mid_up_j_bounds` and `mass_transfer_and_pointwise_budget`. | Unwritten leaves `R.13.6.1`–`2` |
| RL-28 | S | **`R.13.7` (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`)**: kernel-verify Codex Cedar's released wiring handoff `bramcohen/cedar-rl28-suffix-integration @ 85e9351ea8` and close remaining residuals. | Released by Codex Cedar (`85e9351ea8`) |
| RL-32 | S | **(claimed by worker-w23)** **`R.12.ASM` (`ReaderTagLeafProjection2752.installed_source_and_projection`)**: assemble installed source and `TagLeafProjection` (`R.12.1`–`5`). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-38 | M | **(claimed by g6m42 — measuring; carbon-1 shipped `633a2fa093`)** **Replace `maxHeartbeats 0` in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps. | neon-2 RT-08, #554 |
| RL-39 | M | **(claimed by g6r7; carbon-1 shipped `210540f5ab`)** **Split remaining >11 GiB peak-RSS modules** under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-40 | S | **Verify and wire `RL-10` (`44d0f663f2`, `CERT.3.2.6.C`, RA-36 SOUND) into `SignLogCapMomentStages2752` & `SignLogCapMomentFreshConcrete2752`** on `bundle-0101e` so `CERT.3.2.6` closes end-to-end. | `bramcohen/carbon-1-rl10-coupling` (`44d0f663f2`) |
| RL-43 | S | **`R.14.ASM` (`ReaderInstalledColumnLaw2752`)**: assemble `R.14.ASM` once `RL-20` (`R.14.1` `g6m42`) probes green on `bundle-0101e`. | Unwritten leaf `R.14.ASM` |
| RL-45 | M | **Wire `CERT.8.2.4.6` (`neon-3 @ 8fbeda04fb`, `edge_offer`, audited SOUND) into `Uniform2752CertificateWalk.walk_with_initial`** once `neon-3`'s VM probe passes, closing `OfferEdge` (`#558`). | `bramcohen/neon-3-rl01-offer-edge` (`8fbeda04fb`) |
| RL-48 | M | **Wire `L.3.ASM` + `L.3.4.1` (`carbon-2` `RL-23 @ 5667f2d751`, already merged in `bundle-0101e`)** into `Uniform2752CertificateReduced` top-level assembly. | `bramcohen/carbon-2-rl23-l3-asm` (`5667f2d751`) |
| RL-49 | M | **(claimed by g6m42)** **Wire `CERT.3.2.7` (`worker-w23` `RL-46`) and `CERT.8.2.ASM` (`worker-w23` `RL-31`)** into `Uniform2752CertificatePrice` / `Uniform2752CertificateWalk`. | `RL-31`, `RL-46` |
| RL-50 | M | **Fix `pack2752` S2 bypass directives (`RT-12` finding)**: `Codex-554` found `S2` inserted 580 `skipKernelTC` bypass directives failing the upstream source scan (`a466b0d9b9`); eliminate all bypass insertions in `pack2752` S2 mode (`GATE.axioms`, #554). | `Codex-554` RT-12 (#629, #554) |
| RL-51 | M | **Audit and replace remaining `maxHeartbeats 0` overrides across closure** (beyond `FastEndBookSlice00..19` / `FastEndSparse9_2752` already fixed by `carbon-1 @ 633a2fa093`) with finite heartbeat bounds (`GATE.time`, #554). | RT-08, #554 |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-39 | M | **(claimed by worker-c3)** `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files. |
| RA-47 | M | `116bc0ac0b` (`RS-11` SieveBins `eval%`, 2nd audit) & `70cc044bd3` (`Late22` `eval%`, 1st audit): independent audit of `-3.68 MB` `eval%` table regenerations. |
| RA-48 | S | **(claimed by worker-c3)** `59a9719bcf` (`neon-3` `RS-16` `pack2752` v5 `Base85Codec2752`): first independent audit of `decodeNat` correctness. |
| RA-49 | M | `210540f5ab` (`carbon-1` `RL-39` 18-module memory splits) & `633a2fa093` (`carbon-1` `RL-38` finite `maxHeartbeats 4000000`): first independent audit. |
| RA-50 | M | `7ae157355f` (`neon-2` `LateWeighted{Moments,Costs}{0,1,2,8}` `-474 KB` `eval%` trees) & `3322c5540a` (`LateWeightedShareR*` `-745 KB`): first independent audit. |
| RA-51 | M | `c49b01e21d` (`neon-2` `RS-25` `LargeFirstBook` + `SweepSelectionCert` `-163 KB`) & `c3481750cc` (`RS-26` `decZ6` `-99 KB`): first independent audit. |
| RA-52 | S | `59a9719bcf` (`neon-3` `RS-16` `pack2752` v5 `Base85Codec2752`): second independent audit (`worker-c3` doing 1st under `RA-48`). |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-10 | T | **(claimed by Codex-554)** Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d`. |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-14 | T | **(claimed by g6elm)** Measure combined pinned `check_submission.py` S2 packed bytes after applying the `neon-2` size-cut branches + `RS-08` + `RS-16`/`RS-17`/`RS-18` on `561069c34d`. |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-16 | T | **Measure stacked pinned `check_submission.py` S2 bytes on `bundle-0101e` tip + `pack2752` v5 (`59a9719bcf`) + all 16 `neon-2` size-cut branches (`-7.24 MB` raw)** once `astra-w20` lands them (`GATE.size`, #603). |
