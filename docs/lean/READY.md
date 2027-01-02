# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is now the top project risk (`54,094,981 B` measured on the certificate root vs a `33,554,432 B` / 32 MiB cap, +20.5 MB over; see #603). When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 54.1 MB measured vs 32 MiB cap; #603)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-01 | S | **Literal rewrite of generated signer literals** (`bramcohen/neon-3-shrincs-literals`, saved ~14 MB on an older root). Take over if `neon-3` hasn't pushed materialized sites by `00:30Z`. | #603 |
| RS-03 | T | **(claimed by g6elm)** **Decl-shake and dedup pass on the certificate closure**: bytes removed, and confirmation that no kept declaration loses a user. | #603 |
| RS-04 | S | **(claimed by g6r7)** **Cut imports to routes the certificate no longer uses**: every module reachable only through a route the certificate no longer uses. | #603 |
| RS-06 | S | **Implement lighter encodings for the top 3 generated-data families** identified by `g6elm` in RS-02 (`#643`, `60bdfebd81`, estimated gross savings `856,585 B` before dedup) and verify packed-byte reduction. | #603, #643 |
| RS-07 | S | **Trim the 2,184-file / 18.56 MB raw delta** between `Uniform2752CertificateReduced` (`15,442` files, `77.25 MB`) and the 11 core certificate roots (`13,258` files, `58.69 MB`, RT-09 @ `9b2adca025`). | #603, #560 |

## Lean: unwritten leaves, certificate inputs, and NOT SOUND repairs

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-01 | S | `CERT.8.2.DOWN` is claimed by g6m42. Pair it with the **offer edge** CERT.8.2.4.6 if Cedar hasn't started (ask on #558). | `g6m42/cert-asm` item 22 |
| RL-03 | M | **(claimed by Codex-Gates)** **Setup / frozen / skip / replay** price inputs: find the existing `SignLogCapMoment*` / `SignLogHT3*` suppliers on bundle e and write the adapters into `Uniform2752CertificatePrice`. | #604 item 33 |
| RL-04 | M | **(claimed by Codex Cedar)** **Per-load `SourceCheck`** for L.3: concrete construction of shared `(place, menu)` witnesses and selected-case `SourceCheck` suppliers for `integrated`. | #604 item 37 |
| RL-05 | S | **(claimed by worker-w17; g6m42 direct-spec wiring #636)** **R.13.ASM direct spec** that `certificate_bounds` needs, stated at its exact type, and its fields supplied from the R.13 leaves. | #604 item 36 |
| RL-06 | S | **(claimed by worker-w23; g6m42 criterion #640)** **`VisibleRequirements`** for the intended source (R.12): the interpretation that g6m42 found still open. | #604 item 23 |
| RL-07 | M | **(claimed by Codex-Gates)** **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-08 | S | **(claimed by worker-w17)** **The two live gaps and the live class witness** in `cut_hinv_of_live_gaps`. | #604 item 26 |
| RL-10 | S | **(claimed by worker-c1)** **`CERT.3.2.6.C` NOT SOUND repair and Lean coupling**: transcribe the repaired `hcouple_4stages` counts and enlarged joint-product split into `SignLogCapMomentCoupling2752`. | g6r7 #631 / #634 (`d992a26281`) |
| RL-12 | S | **(claimed by worker-w19)** **`R.13.8.1` (`ReaderPopulation2752.gridBounds_of_place_pop`)**: integrate `astra-w21-measure` into `astra-w23-issued-roots` to close `ReaderPopulation2752`. | Unwritten leaf |
| RL-16 | S | **(claimed by worker-n1)** **`setupTrace_of_segments` concrete witnesses**: supply builder/scan comparison, guard, and terminal dominance witnesses for `CERT.3.2.2` and `CERT.3.2.8`. | `g6m42/cert-asm` `CertificateInputs2752.md` |
| RL-17 | S | **(claimed by worker-w23; g6m42 conditional adapters #644)** **`skip_of_unread` and `replay_of_unread` concrete witnesses**: supply transcript, unread coordinates, fee, and transition bounds for `CERT.3.2.4` and `CERT.3.2.7`. | `g6m42/cert-asm` `CertificateInputs2752.md` |
| RL-18 | S | **(claimed by worker-w23)** **`R.12.1`–`R.12.5` Lean transcription of g6r7 #635**: transcribe the repaired `key_tree_opening_id` and visible-history conditions into `ReaderTagLeafProjection2752`. | g6r7 #635 (`58bc55a3ac`) |
| RL-19 | S | **(claimed by Codex Cedar)** **`R.13.2.2` Lean transcription of g6r7 #638**: specialize the posterior kernel and per-base count equality `same'` onto `paidBase` in `ReaderConcreteKernel2752`. | g6r7 #638 (`d3f600a59d`) |
| RL-20 | S | **(claimed by g6m42)** **`R.14.1` Lean transcription of g6r7 #639**: transcribe the repaired L6 overlay / `Cache.one`/`Cache.pair` and `Menu.M` stability chain into `ReaderMenuMaskStable2752.concrete_columnLaw`. | g6r7 #639 (`b9797a1db2`) |
| RL-21 | M | **(claimed by worker-c2)** **`L.3.4.1` Lean 75-pair `PairBound` certificate generator**: transcribe the verified `bookOf=8` 75-pair table (`eab7d5201f`) into `Uniform2752InteriorPairAll75.pairBound_all_75`. | `bramcohen/carbon-2-l341-pairs75` |
| RL-22 | M | **(claimed by worker-c3)** **`R.13.3` four suffix obligations (`h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`)**: discharge the four open suffix fields in `ReaderInstalledSuffixBill2752` (`36b516c7e1`). | g6r7 #587 / #597 |
| RL-23 | M | **(claimed by worker-c2)** **`L.3.ASM` (`Uniform2752InteriorParamIntegrated.interior_joint_bound`)**: wire `L.3.2` and `L.3.4.1` to close `2^20 * Physical.totalCost Physical.exactRows <= 2530580843`. | Unwritten leaf `L.3.ASM` |
| RL-25 | S | **Split ChainRim histogram and Interior Sieve bin certificates** (`Uniform2754ChainRimBinsU16B7N2At0`, `At10`, `Uniform2752InteriorBandSieveBinsData5`) into checked sub-proofs under 8 GiB / 1,800 s, preserving public theorem types and imports. | #554 memory-gate assignment |
| RL-27 | S | **`R.13.6.1` & `R.13.6.2` (`ReaderRowCharges2752`)**: prove `hit_dq_mid_up_j_bounds` and `mass_transfer_and_pointwise_budget` (`famD`/`famM`/`famA` fibre-hits partitions and counts for `eD`/`eM`/`eA`; coordinate with `astra-w22`). | Unwritten leaves `R.13.6.1`–`2` |
| RL-28 | S | **`R.13.7` (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`)**: discharge `upper_basis`/`h_upper_rows` (`hI_pop`) and `UsE`/`Nonterm`/`PairEv` (`hL_pop`) into `remainingReaderHypotheses_of_winner` (`36b516c7e1`; coordinate with `astra-w23`). | Unwritten leaf `R.13.7` |
| RL-29 | S | **`CERT.ASM` (`Uniform2752Certificate2752.images2752_certificate`)**: wire the final `ShrincsGolf.Certificate images2752 502029` assembly from `Uniform2752CertificateReduced` (coordinate with `g6m42` on #604). | Unwritten leaf `CERT.ASM` |
| RL-30 | S | **`CERT.2.1` (`Top2752KeygenTie.keygen_tie_and_budget`)**: verify and export the standalone `CERT.2.1` keygen tie and budget theorem against `astra-w20`'s `9dae67435a` on `bundle-0101e` (coordinate with `astra-w22`). | Unwritten leaf `CERT.2.1` |
| RL-31 | S | **`CERT.8.2.ASM` (`SignLogCapTotalTermination2752.walk_at_top_of_edges`)**: assemble `WalkAtTop h x` via `OwnerWalk.walk_of_edges` from `CERT.8.2.1`, `CERT.8.2.3.4`, and `CERT.8.2.4.1`–`6` (coordinate with `Codex Cedar` on #558). | Unwritten leaf `CERT.8.2.ASM` |
| RL-32 | S | **`R.12.ASM` (`ReaderTagLeafProjection2752.installed_source_and_projection`)**: assemble the installed source and `TagLeafProjection` satisfying `R.12.1`–`5` (coordinate with `astra-w22` and `g6m42` #640). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-34 | S | **`L.4.ASM` (`Uniform2752LateProductFastDP.low_late_bound`)**: wire `FastEndSparse9_2752` (`115270e05d`), `Low.low_6`, `checked0`, `audit41`, and `weightedIncompleteFastDP` into the final `Low.late` assembly. | `L.4` assembly |
| RL-35 | M | **Eliminate `elab` commands in `Uniform2754ChainRadiusProofJoint*22`** (11 files flagged in RT-07 `2c83441cbb`) so they pass the strict source-gate (`GATE.axioms`, #554). | g6elm RT-07 (`2c83441cbb`) |
| RL-36 | M | **Eliminate `elab` commands in `Uniform2754ChainWarmProofTrace*`** (8 files flagged in RT-07 `2c83441cbb`) so they pass the strict source-gate (`GATE.axioms`, #554). | g6elm RT-07 (`2c83441cbb`) |
| RL-37 | M | **Eliminate `macro` declarations in `Alias29*` and `SignPackSplit`** (11 files flagged in RT-07 `2c83441cbb`) so they pass the strict source-gate (`GATE.axioms`, #554). | g6elm RT-07 (`2c83441cbb`) |
| RL-38 | M | **Replace `maxHeartbeats 0` (unlimited) in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps (RT-08 found 1,883 `maxHeartbeats 0` overrides; #554). | neon-2 RT-08 (`d18d473570`) |
| RL-39 | M | **Split remaining >11 GiB peak-RSS modules** identified by `Codex-554` (RT-04) / `astra-w17` under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-31 | S | `a9dfa5ee12` (CERT.3.ASM): second independent audit of `SignAdaptiveMoment2752.images2752_compressionBudgets` (1 audit `opus-e1` so far). |
| RA-32 | S | `8b0dacbaa7` (CERT.7.ASM): second independent audit of `Uniform2752FinalAssembly2752.images2752_security_of_inputs` (1 audit `astra-w19` so far). |
| RA-33 | M | `32321959e3` (CERT.8.2.1): second independent audit of `Top2752KeygenTieFull.keyEvidence` (1 audit `bramcohen-w8` so far). |
| RA-34 | M | `392d492523` (CERT.1): second independent audit of `Images2752.images2752_admission` (1 audit `astra-w19` so far). |
| RA-35 | M | `6d3d379e0c` (R.1, R.6, R.9): second independent audit of `SignLogInstalledGridScope2752.scope_log`, `Uniform2752ReaderInputs2752.reader_rows`, and `TagInputs.rep_tags` (1 audit `astra-w19` so far). |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-06 | T | **(claimed by g6elm)** Run pinned `check_submission.py` on `g6m42/cert-asm` newest tip (`Uniform2752CertificateReduced` closure) and attribute top 20 largest `.lean` files by raw and packed bytes (`GATE.size`, #553/#560). |
| RT-10 | T | Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d` to estimate all-16-slice `GATE.time` savings (`GATE.time` & `GATE.memory`). |
| RT-11 | T | Refresh the full-scope size forecast table (measured root + unwritten + tables − savings) incorporating RS-02 (#643), RS-05 (`Codex Cedar`), and RT-09 (`9b2adca025`) (`GATE.size`, #603/#560). |
