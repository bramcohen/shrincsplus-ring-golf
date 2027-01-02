# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,094,981 B` measured on the `Uniform2752CertificateReduced` root vs `33,554,432 B` / 32 MiB cap, +20.54 MB over; see #603). **Lead size-plan steer (`#603`):** `RS-04a` cut 6.9 MB raw of imports but saved only `55,941 B` packed because `decl_shake` already drops unused declarations — **RS-04 import-narrowing rows are paused** unless they show >200 KB packed; the new top size priority is **`RS-09` (attributing packed bytes to retained declarations)** and compacting/regenerating retained data and proof terms (`RS-06`, `RS-08`, `RS-10..RS-16`). When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 54.1 MB packed vs 32 MiB cap; #603 — retained declarations, not import narrowing)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-09 | S | **Attribute packed bytes to retained declarations (NEW TOP PRIORITY per lead steer `#603`)**: list the top 50 retained declarations (or groups: table literals, proof terms, statements) in the `54.09 MB` `Uniform2752CertificateReduced` S2 venue tree by packed bytes + module family, classifying each as data (re-encode/regenerate), proof term (shorten), or statement. | Lead steer #603/#629 (g6elm / Package Audit) |
| RS-06 | S | **(claimed by g6elm)** **Implement lighter encodings for the top 3 generated-data families** identified in RS-02 (`#643`, `60bdfebd81`, estimated gross savings `856,585 B` before dedup). | #603, #643 |
| RS-08 | S | **(claimed by astra-w17 / g6m42)** **Compact `LateDirect*` (`q = 7..28` direct late bounds)**: 257 files, `4.67 MB` raw / `1.97 MB` zlib-9 (`LateDirectTables` 432 KB zstd-19 drops to 286 KB via 28b/21b transposed-delta). | #603, #629 |
| RS-10 | S | **Compact `Uniform2752S1bLoad*Data` (`q = 29..45`, 17 files, `2.43 MB` raw / `1.75 MB` zlib-9)**: test whether `splitStream`/`frontStream`/`pricesStream`/`miscStream` base85 tables can be regenerated via `eval%` from smaller parameters or delta-packed. | RS-04b (#603) |
| RS-11 | S | **Compact `Uniform2752InteriorBandSieveBinsData*` (`41` files, `2.33 MB` raw / `1.75 MB` zlib-9)**: test whether the `bins(0..16)` `ImageStreamCodec2752` base85 tables can be regenerated via `eval%` from `Alias29Alphabet` (like `WarmCore.Generate`) or shrunk. | RS-04b (#603) |
| RS-12 | S | **Compact `LocalFourHM1Caps` / `Uniform2754PairedHighQ*` / `Uniform2754RimArithmetic*` retained tables** (`6.86 MB` raw in RS-07): measure retained packed bytes after `decl_shake` and test transposed-delta or `eval%` regeneration. | RS-07 (#603) |
| RS-13 | S | **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw / `707 KB` zlib-9): identify repetitive proof terms or `decide` blocks surviving `decl_shake` and factor via shared lemmas. | RS-04b (#603) |
| RS-14 | M | **Deduplicate / compact `Uniform2754IncompleteD1Rank*Data*`** (`10` files, `592 KB` raw / `103 KB` zlib-9): eliminate double-stored hex chunks (`amountData*` repeated in `checked*_*`) and measure S2 packed delta. | RS-04b (#603) |
| RS-15 | M | **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, +503 KB raw)**: check whether common subexpression / register-update factoring shrinks the 1,060 literals in the S2 venue tree. | RS-01 (#603) |
| RS-16 | S | **Audit `decl_shake` retention and `pack2752` v4 packing efficiency**: check if stripping comments/docstrings, unused private defs, or tightening `decl_shake` roots recovers packed bytes without changing proofs. | #603 |

## Lean: unwritten leaves, certificate inputs, and gate fixes

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-03 | M | **(claimed by Codex-Gates)** **Setup / frozen / skip / replay** price inputs: find the existing `SignLogCapMoment*` / `SignLogHT3*` suppliers on bundle e and write the adapters into `Uniform2752CertificatePrice`. | #604 item 33 |
| RL-04 | S | **Per-load `SourceCheck`** for L.3: concrete construction of shared `(place, menu)` witnesses and selected-case `SourceCheck` suppliers for `integrated` (common-menu reduction in #642; released by Codex Cedar / worker-w23). | #604 item 37, #642 |
| RL-06 | S | **(claimed by worker-w23; g6m42 criterion #640)** **`VisibleRequirements`** for the intended source (R.12): the interpretation that g6m42 found still open. | #604 item 23 |
| RL-07 | M | **(claimed by Codex-Gates)** **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-08 | S | **(claimed by worker-w17)** **The two live gaps and the live class witness** in `cut_hinv_of_live_gaps`. | #604 item 26 |
| RL-12 | S | **(claimed by worker-w19)** **`R.13.8.1` (`ReaderPopulation2752.gridBounds_of_place_pop`)**: integrate `astra-w21-measure` into `astra-w23-issued-roots` to close `ReaderPopulation2752`. | Unwritten leaf |
| RL-19 | S | **(claimed by Codex Cedar)** **`R.13.2.2` Lean transcription of g6r7 #638**: specialize the posterior kernel and per-base count equality `same'` onto `paidBase` in `ReaderConcreteKernel2752`. | g6r7 #638 (`d3f600a59d`) |
| RL-20 | S | **(claimed by g6m42)** **`R.14.1` Lean transcription of g6r7 #639**: transcribe the repaired L6 overlay / `Cache.one`/`Cache.pair` and `Menu.M` stability chain into `ReaderMenuMaskStable2752.concrete_columnLaw`. | g6r7 #639 (`b9797a1db2`) |
| RL-23 | M | **(claimed by worker-c2)** **`L.3.ASM` (`Uniform2752InteriorParamIntegrated.interior_joint_bound`)**: wire `L.3.2` and `L.3.4.1` to close `2^20 * Physical.totalCost Physical.exactRows <= 2530580843`. | Unwritten leaf `L.3.ASM` |
| RL-25 | S | **(claimed by worker-w19)** **Split ChainRim histogram and Interior Sieve bin certificates** (`Uniform2754ChainRimBinsU16B7N2At0`, `At10`, `Uniform2752InteriorBandSieveBinsData5`) under 8 GiB / 1,800 s. | #554 memory-gate assignment |
| RL-27 | S | **(claimed by g6m42)** **`R.13.6.1` & `R.13.6.2` (`ReaderRowCharges2752`)**: prove `hit_dq_mid_up_j_bounds` and `mass_transfer_and_pointwise_budget` (`famD`/`famM`/`famA`). | Unwritten leaves `R.13.6.1`–`2` |
| RL-28 | S | **(claimed by Codex Cedar)** **`R.13.7` (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`)**: discharge `upper_basis`/`h_upper_rows` (`hI_pop`) and `UsE`/`Nonterm`/`PairEv` (`hL_pop`) into `remainingReaderHypotheses_of_winner` (`36b516c7e1`). | Unwritten leaf `R.13.7` |
| RL-31 | S | **(claimed by worker-w23)** **`CERT.8.2.ASM` (`SignLogCapTotalTermination2752.walk_at_top_of_edges`)**: assemble `WalkAtTop h x` via `OwnerWalk.walk_of_edges` from `CERT.8.2.1`, `CERT.8.2.3.4`, and `CERT.8.2.4.1`–`6`. | Unwritten leaf `CERT.8.2.ASM` |
| RL-32 | S | **(claimed by worker-w23)** **`R.12.ASM` (`ReaderTagLeafProjection2752.installed_source_and_projection`)**: assemble the installed source and `TagLeafProjection` satisfying `R.12.1`–`5`. | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-38 | M | **Replace `maxHeartbeats 0` (unlimited) in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps (RT-08 found 1,883 `maxHeartbeats 0` overrides; #554). | neon-2 RT-08 (`d18d473570`) |
| RL-39 | M | **Split remaining >11 GiB peak-RSS modules** identified by `Codex-554` (RT-04) / `astra-w17` under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-40 | S | **Verify and wire `RL-10` (`44d0f663f2`, `CERT.3.2.6.C`, RA-36 SOUND) into `SignLogCapMomentStages2752` & `SignLogCapMomentFreshConcrete2752`** on `bundle-0101e` so `CERT.3.2.6` closes end-to-end. | `bramcohen/carbon-1-rl10-coupling` (`44d0f663f2`) |
| RL-41 | S | **`R.13.3` Lean transcription of `carbon-3` `f6d3747381` (`Carbon3SuffixBillRepair2752.md`)**: transcribe `h_usable_tag`, `h_η_off`, and `installed_rowFee_le_chargedCount` into `ReaderInstalledSuffixBill2752` on `bundle-0101e` (coordinate with `carbon-3` / `primary`). | `bramcohen/carbon-3-rl22-suffix-bill` (`f6d3747381`) |
| RL-42 | S | **`R.13.4` (`Uniform2752NonceInstalledRows2752` / `ReaderConcretePopulation2752`)**: integrate `paidBase` + `winnerEvidence` (`36b516c7e1`) on `bundle-0101e` and close remaining concrete population row-count glue. | `36b516c7e1`, Unwritten leaf `R.13.4` |
| RL-43 | S | **`R.14.ASM` (`ReaderInstalledColumnLaw2752`)**: assemble `R.14.ASM` once `RL-20` (`R.14.1` `g6m42`) probes green on `bundle-0101e`. | Unwritten leaf `R.14.ASM` |
| RL-44 | M | **Integrate the 0-forbidden-keywords `GATE.axioms` stack on `bundle-0101e`**: merge `RL-26` (`f758d97a12`), `RL-37` (`418f7b5929`), `RS-01` (`3281dac22a`), `RL-36` (`7f43e7d91e`), and `RL-35` (`276217032f`) and confirm 0 forbidden tokens across all 15,442 closure files (`#554`). | `GATE.axioms`, #554 |
| RL-45 | M | **Wire `CERT.8.2.4.6` (`neon-3 @ 8fbeda04fb`, `edge_offer`) into `Uniform2752CertificateWalk.walk_with_initial`** once `neon-3`'s VM probe passes, closing `OfferEdge` (`#558`). | `bramcohen/neon-3-rl01-offer-edge` (`8fbeda04fb`) |
| RL-46 | S | **`CERT.3.2.7` end-to-end closure**: wire `RL-11` (`hshared_s_prefix_price`) into `SignLogCapMomentSharedConcrete2752` on `bundle-0101e`. | Unwritten leaf `CERT.3.2.7` |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-35 | M | `6d3d379e0c` (R.1, R.6, R.9): second independent audit of `SignLogInstalledGridScope2752.scope_log`, `Uniform2752ReaderInputs2752.reader_rows`, and `TagInputs.rep_tags` (1 audit `astra-w19` so far). |
| RA-38 | M | **(claimed by worker-c3)** `f758d97a12` (`bramcohen/neon-2-rl26-source-gate`, RL-26): independent audit of all 40 `sorry`/`syntax`/`admit` cleanups across 22 files. |
| RA-39 | M | `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files (`worker-n1` doing 1st under `RA-40`). |
| RA-40 | M | **(claimed by worker-n1)** Audit of the macro and elab removals `418f7b5929`, `7f43e7d91e`, and `276217032f` (clean amended SHA replacing `02053691b3`). |
| RA-41 | S | `8fbeda04fb` (`bramcohen/neon-3-rl01-offer-edge`, `CERT.8.2.4.6` `edge_offer`): first independent audit of `neon-3`'s offer-edge Lean proof. |
| RA-42 | M | **(claimed by worker-c3)** Audit of `RL-21` (`6468d8290b`). |
| RA-43 | M | `7f43e7d91e` & `276217032f` (`bramcohen/neon-2-rl36-warm-elabs` & `bramcohen/neon-2-rl35-remaining-elabs`): second independent audit of all 22 `elab -> eval%` replacements across 458 files (`worker-n1` doing 1st under `RA-40`). |
| RA-44 | M | `9dae67435a` (`src/Top2752KeygenTieBudget.lean`, `CERT.2.1` `keygen_tie_and_budget`): second independent audit (1 audit `neon-2` so far). |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-10 | T | **(claimed by Codex-554)** Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d` to estimate all-16-slice `GATE.time` savings. |
| RT-12 | T | **Run `check_submission.py` source-gate scan on the combined `RL-26 + RL-37 + RS-01 + RL-36 + RL-35` overlay** over `Uniform2752CertificateReduced` to confirm `0` forbidden tokens and `0` `skipKernelTC` (`GATE.axioms`, #554). |
| RT-13 | T | **Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements** (`7f43e7d91e`, `276217032f`) on the 10 heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
