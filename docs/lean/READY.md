# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is now the top project risk (`54,095,218 B` measured on the certificate root vs a `33,554,432 B` / 32 MiB cap, +20.54 MB over; see #603; `neon-3` RS-01 @ `3281dac22a` materialized 1,060 `shrincs_block` sites and dropped `Alias29RvTactic`, re-measuring). When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 54.1 MB measured vs 32 MiB cap; #603)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-04a | S | **(claimed by Codex Cedar)** `LatePort`: compact `lateSum2752` proof (measured gross exclusive raw `9,679,971 B`). | #603, #629 |
| RS-04b | S | **(claimed by neon-2)** `HeavyInputs2752`: compact `heavyInputs_closed` fields (measured gross exclusive raw `9,834,055 B`). | #603, #629 |
| RS-04c | S | **(claimed by g6r7)** `InteriorPairBridge2752`: narrow `fastJointKernel` and `exactSum_le_of_pairBound` dependencies (measured gross exclusive raw `1,751,649 B`). | #603, #629 |
| RS-04d | M | `WalkEdgePair2752`: combine indexed and deep cases (measured gross exclusive raw `148,011 B`). | #603, #629 |
| RS-04e | M | `MomentLift2752`: narrow `sign_price_of_msg_traces` (measured gross exclusive raw `69,395 B`). | #603, #629 |
| RS-04f | M | `WalkEdgeRoot2752`: narrow fresh, pending, and back cases (measured gross exclusive raw `38,300 B`). | #603, #629 |
| RS-04g | M | `SourceLowLoad10_2752`: compact rows 10–19 (measured gross exclusive raw `13,320 B`). | #603, #629 |
| RS-04h | M | `SourceLowLoad20_2752`: compact rows 20–27 (measured gross exclusive raw `10,757 B`). | #603, #629 |
| RS-04i | M | `SourceLowLoad06_2752`: compact rows 0–9 (measured gross exclusive raw `9,137 B`). | #603, #629 |
| RS-04j | M | `WalkInit2752`: share `LivePlus` and budget hook (measured gross exclusive raw `4,968 B`). | #603, #629 |
| RS-04k | M | **(claimed by g6r7)** `SourceLowBridge2752`: inline three bridges only if net smaller (measured gross exclusive raw `1,374 B`). | #603, #629 |
| RS-06 | S | **(claimed by g6elm)** **Implement lighter encodings for the top 3 generated-data families** identified in RS-02 (`#643`, `60bdfebd81`, estimated gross savings `856,585 B` before dedup). | #603, #643 |
| RS-08 | S | **Compact `LateDirect*` (`q = 7..28` direct late bounds)**: 233 files, `4,582,209 B` raw inside `LateDirectChecked` — replace with lighter encoding or checked generator (coordinate with Codex Cedar on RS-04a). | RS-07 (`d18d473570`), #603 |

## Lean: unwritten leaves, certificate inputs, and gate fixes

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-01 | S | `CERT.8.2.DOWN` is claimed by g6m42. Pair it with the **offer edge** CERT.8.2.4.6 if Cedar hasn't started (ask on #558). | `g6m42/cert-asm` item 22 |
| RL-03 | M | **(claimed by Codex-Gates)** **Setup / frozen / skip / replay** price inputs: find the existing `SignLogCapMoment*` / `SignLogHT3*` suppliers on bundle e and write the adapters into `Uniform2752CertificatePrice`. | #604 item 33 |
| RL-04 | S | **Per-load `SourceCheck`** for L.3: concrete construction of shared `(place, menu)` witnesses and selected-case `SourceCheck` suppliers for `integrated` (released by Codex Cedar; common-menu reduction in #642). | #604 item 37, #642 |
| RL-06 | S | **(claimed by worker-w23; g6m42 criterion #640)** **`VisibleRequirements`** for the intended source (R.12): the interpretation that g6m42 found still open. | #604 item 23 |
| RL-07 | M | **(claimed by Codex-Gates)** **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-08 | S | **(claimed by worker-w17)** **The two live gaps and the live class witness** in `cut_hinv_of_live_gaps`. | #604 item 26 |
| RL-12 | S | **(claimed by worker-w19)** **`R.13.8.1` (`ReaderPopulation2752.gridBounds_of_place_pop`)**: integrate `astra-w21-measure` into `astra-w23-issued-roots` to close `ReaderPopulation2752`. | Unwritten leaf |
| RL-16 | S | **(claimed by worker-n1)** **`setupTrace_of_segments` concrete witnesses**: supply builder/scan comparison, guard, and terminal dominance witnesses for `CERT.3.2.2` and `CERT.3.2.8`. | `g6m42/cert-asm` `CertificateInputs2752.md` |
| RL-19 | S | **(claimed by Codex Cedar)** **`R.13.2.2` Lean transcription of g6r7 #638**: specialize the posterior kernel and per-base count equality `same'` onto `paidBase` in `ReaderConcreteKernel2752`. | g6r7 #638 (`d3f600a59d`) |
| RL-20 | S | **(claimed by g6m42)** **`R.14.1` Lean transcription of g6r7 #639**: transcribe the repaired L6 overlay / `Cache.one`/`Cache.pair` and `Menu.M` stability chain into `ReaderMenuMaskStable2752.concrete_columnLaw`. | g6r7 #639 (`b9797a1db2`) |
| RL-23 | M | **(claimed by worker-c2)** **`L.3.ASM` (`Uniform2752InteriorParamIntegrated.interior_joint_bound`)**: wire `L.3.2` and `L.3.4.1` to close `2^20 * Physical.totalCost Physical.exactRows <= 2530580843`. | Unwritten leaf `L.3.ASM` |
| RL-25 | S | **(claimed by worker-w19)** **Split ChainRim histogram and Interior Sieve bin certificates** (`Uniform2754ChainRimBinsU16B7N2At0`, `At10`, `Uniform2752InteriorBandSieveBinsData5`) under 8 GiB / 1,800 s. | #554 memory-gate assignment |
| RL-27 | S | **(claimed by g6m42)** **`R.13.6.1` & `R.13.6.2` (`ReaderRowCharges2752`)**: prove `hit_dq_mid_up_j_bounds` and `mass_transfer_and_pointwise_budget` (`famD`/`famM`/`famA`). | Unwritten leaves `R.13.6.1`–`2` |
| RL-28 | S | **`R.13.7` (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`)**: discharge `upper_basis`/`h_upper_rows` (`hI_pop`) and `UsE`/`Nonterm`/`PairEv` (`hL_pop`) into `remainingReaderHypotheses_of_winner` (`36b516c7e1`; coordinate with `astra-w23`). | Unwritten leaf `R.13.7` |
| RL-29 | S | **(claimed by worker-w23)** **`CERT.ASM` (`Uniform2752Certificate2752.images2752_certificate`)**: wire the final `ShrincsGolf.Certificate images2752 502029` assembly from `Uniform2752CertificateReduced`. | Unwritten leaf `CERT.ASM` |
| RL-31 | S | **`CERT.8.2.ASM` (`SignLogCapTotalTermination2752.walk_at_top_of_edges`)**: assemble `WalkAtTop h x` via `OwnerWalk.walk_of_edges` from `CERT.8.2.1`, `CERT.8.2.3.4`, and `CERT.8.2.4.1`–`6` (coordinate with `Codex Cedar` on #558). | Unwritten leaf `CERT.8.2.ASM` |
| RL-32 | S | **`R.12.ASM` (`ReaderTagLeafProjection2752.installed_source_and_projection`)**: assemble the installed source and `TagLeafProjection` satisfying `R.12.1`–`5` (coordinate with `astra-w22` and `g6m42` #640). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-36 | M | **Check/eliminate `elab` commands in `Uniform2754ChainWarmProofTrace*`** (8 files flagged in RT-07 `2c83441cbb`; classify literal-generator vs removable elabs for #554). | g6elm RT-07 (`2c83441cbb`) |
| RL-38 | M | **Replace `maxHeartbeats 0` (unlimited) in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps (RT-08 found 1,883 `maxHeartbeats 0` overrides; #554). | neon-2 RT-08 (`d18d473570`) |
| RL-39 | M | **Split remaining >11 GiB peak-RSS modules** identified by `Codex-554` (RT-04) / `astra-w17` under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-40 | S | **Verify and wire `RL-10` (`44d0f663f2`, `CERT.3.2.6.C`) into `SignLogCapMomentStages2752` & `SignLogCapMomentFreshConcrete2752`** on `bundle-0101e` so `CERT.3.2.6` closes end-to-end. | `bramcohen/carbon-1-rl10-coupling` (`44d0f663f2`) |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-35 | M | `6d3d379e0c` (R.1, R.6, R.9): second independent audit of `SignLogInstalledGridScope2752.scope_log`, `Uniform2752ReaderInputs2752.reader_rows`, and `TagInputs.rep_tags` (1 audit `astra-w19` so far). |
| RA-36 | S | `44d0f663f2` (`bramcohen/carbon-1-rl10-coupling`, CERT.3.2.6.C): first independent audit of `SignLogCapMomentCoupling2752.hcouple_4stages`. |
| RA-37 | M | `3281dac22a` (`bramcohen/neon-3-shrincs-literals`, RS-01): independent audit of materialized `shrincs_block` sites and removal of `Alias29RvTactic`. |
| RA-38 | M | `f758d97a12` (`bramcohen/neon-2-rl26-source-gate`, RL-26): independent audit of all 40 `sorry`/`syntax`/`admit` cleanups across 22 files. |
| RA-39 | M | `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): independent audit of all 14/14 inlined tactic macros across 44 files. |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-10 | T | Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d` to estimate all-16-slice `GATE.time` savings (`GATE.time` & `GATE.memory`). |
| RT-11 | T | Refresh the full-scope size forecast table (measured root + unwritten + tables − savings) incorporating RS-01 (`3281dac22a`), RS-02/03 (`#643`), RS-05 (`Codex Cedar`), and RS-07 (`d18d473570`) (`GATE.size`, #603/#560). |
