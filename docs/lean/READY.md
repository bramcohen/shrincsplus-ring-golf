# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,093,662 B` measured on the `Uniform2752CertificateReduced` root vs `33,554,432 B` / 32 MiB cap, +20.54 MB over; see #603; ~`6.3 MB` of direct S2 cuts are now queued in branches awaiting overlay measurement). **Lead size-plan steer (`#603`):** `RS-04*` import-narrowing rows are paused (`decl_shake` already drops unused decls); focus on retained-data regeneration (`eval%`), base-90/91 literal packing, proof/statement deduplication, and `pack2752` identifier/header compaction (`RS-12..RS-27`). When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 54.09 MB packed vs 32 MiB cap; #603 — retained declarations & pack2752 compaction)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-12 | S | **(claimed by g6r7 — PairedLowProfile)** **Regenerate `Uniform2754PairedLowProfile{17,28}B{7,9}`** from `k=0` coeff-max × `(15+Y)^k` (within `LocalFourHM1Caps`). | RS-07 / RS-09 (#603) |
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw / `707 KB` zlib-9) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)**: check whether common subexpression / register-update factoring shrinks the 1,060 literals in the S2 venue tree. | RS-01 (#603) |
| RS-16 | S | **(claimed by neon-3)** **Audit `decl_shake` retention and `pack2752` v4 packing efficiency** (`54,093,662 B` at `561069c34d`): Base-85 on long decimal literals, unused private defs, tightening roots. | #603 |
| RS-17 | S | **(claimed by g6elm)** **Incremental identifier & namespace shortening** on the `561069c34d` repack, retaining the root statement byte-for-byte. | Lead steer #603 |
| RS-18 | S | **(claimed by Codex Package Audit)** **Coalesce repeated `open` / `namespace` / `variable` headers** (`5.06 MB` boilerplate in RS-09) on the `561069c34d` S2 package. | Lead steer #603 |
| RS-19 | S | **Compact `Uniform2754RimArithmetic*` (`241` files, `1.45 MB` raw)**: regenerate or base-90 pack `RimArithmeticEndExact78Closed2752` (`165 KB`), `RimArithmeticScale*`, and `RimArithmeticReducedL*` via `eval%` + shared lemmas. | RS-07 / RS-09 (#603) |
| RS-20 | S | **Compact `Uniform2754PairedLowWidthRun*` (`364` files, `857 KB` raw)**: replace repeated hex masks and per-file `decide +kernel` boilerplate with shared helpers + `eval%` packed tables. | RS-09 (#603) |
| RS-21 | M | **Compact `Uniform2754ChainLateProofDpSharedCheck*` (`24` files, `146 KB`) and `Uniform2754HighSourceEncoded*` (`168 KB`)** via `eval%` data packing and shared check lemmas. | RS-09 (#603) |
| RS-22 | S | **Rational piecewise upper envelope for `InteriorBandSieve`** (`worker-w23` idea #1, `#629`): replace per-bin witnesses with a piecewise envelope proved at interval endpoints + finite kinks (check exclusive reachability & μG slack first; ~1.9 MB est.). | #629 size ideas |
| RS-23 | S | **Telescoping bank-balance refactor for `SignLogCapChild/Low/Walk`** (`worker-w23` idea #2, `#629`): single pending-children invariant covering arrival, return, and skip together (~177 KB est., 0 μG). | #629 size ideas |
| RS-24 | S | **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`** (`worker-w23` idea #3, `#629`): index directly by installed decoder and project only at boundary (~213 KB est., 0 μG). | #629 size ideas |
| RS-25 | M | **Compact `Uniform2752LargeFirstBook{29..45}` (`194 KB` raw) & `SweepSelectionCert.ratioTable` (`36 KB`)**: parametric book factoring + `eval%` table regeneration (coordinate with `g6elm` RS-13). | RS-09b (#603) |
| RS-26 | M | **`RS-14` phase 2 — compact remaining `185 KB` of `amountData*`/`cacheData*` hex strings** in `Uniform2754IncompleteD1Rank*Data*` via base-90 `eval%` (builds on `4b2f747356`). | RS-14 (#603) |
| RS-27 | S | **Compact remaining top `Uniform2754ChainRadiusProof*` & `Uniform2754ChainWarmProof*` retained proof/statement families** outside `Late22`/`LateWeightedShare`/`InteriorBandTicks` (`RS-09` #603). | RS-09 (#603) |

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
| RL-28 | S | **(claimed by Codex Cedar)** **`R.13.7` (`Uniform2752NonceInstalledPopulation2752.grid_population_residuals`)**: discharge `hI_pop` and `hL_pop` into `remainingReaderHypotheses_of_winner`. | Unwritten leaf `R.13.7` |
| RL-32 | S | **(claimed by worker-w23)** **`R.12.ASM` (`ReaderTagLeafProjection2752.installed_source_and_projection`)**: assemble installed source and `TagLeafProjection` (`R.12.1`–`5`). | Unwritten leaf `R.12.ASM` |
| RL-33 | S | **`R.13.ASM` (`Uniform2752ReaderLogAssembly.installed_reader`)**: wire `RemainingReaderHypotheses` (`remainingReaderHypotheses_of_winner`) into `logReaderOfInputs` to discharge `LogReader a Q` (coordinate with `g6m42` #636). | Unwritten leaf `R.13.ASM` |
| RL-38 | M | **Replace `maxHeartbeats 0` (unlimited) in `FastEndBookSlice00`–`19` and `FastEndSparse9_2752`** with measured finite heartbeat caps (RT-08 found 1,883 `maxHeartbeats 0` overrides; #554). | neon-2 RT-08 (`d18d473570`) |
| RL-39 | M | **Split remaining >11 GiB peak-RSS modules** identified by `Codex-554` (RT-04) / `astra-w17` under 11 GiB Linux RSS (`GATE.memory`, #554). | `GATE.memory`, #554 |
| RL-40 | S | **Verify and wire `RL-10` (`44d0f663f2`, `CERT.3.2.6.C`, RA-36 SOUND) into `SignLogCapMomentStages2752` & `SignLogCapMomentFreshConcrete2752`** on `bundle-0101e` so `CERT.3.2.6` closes end-to-end. | `bramcohen/carbon-1-rl10-coupling` (`44d0f663f2`) |
| RL-41 | S | **(claimed by worker-w17 / worker-w23)** **`R.13.3` Lean transcription of `carbon-3` `f6d3747381` (`Carbon3SuffixBillRepair2752.md`)** into `ReaderInstalledSuffixBill2752`. | `bramcohen/carbon-3-rl22-suffix-bill` (`f6d3747381`) |
| RL-43 | S | **`R.14.ASM` (`ReaderInstalledColumnLaw2752`)**: assemble `R.14.ASM` once `RL-20` (`R.14.1` `g6m42`) probes green on `bundle-0101e`. | Unwritten leaf `R.14.ASM` |
| RL-44 | M | **Integrate the 0-forbidden-keywords `GATE.axioms` stack on `bundle-0101e`**: merge `RL-26` (`f758d97a12`), `RL-37` (`418f7b5929`), `RS-01` (`3281dac22a`), `RL-36` (`7f43e7d91e`), and `RL-35` (`276217032f`) and confirm 0 forbidden tokens across all 15,442 closure files (`#554`). | `GATE.axioms`, #554 |
| RL-45 | M | **Wire `CERT.8.2.4.6` (`neon-3 @ 8fbeda04fb`, `edge_offer`, audited SOUND) into `Uniform2752CertificateWalk.walk_with_initial`** once `neon-3`'s VM probe passes, closing `OfferEdge` (`#558`). | `bramcohen/neon-3-rl01-offer-edge` (`8fbeda04fb`) |
| RL-47 | M | **Integrate `neon-2`'s 9 verified S2 size-cut branches (`-5.87 MB` staged bytes)** (`116bc0ac0b`, `70cc044bd3`, `3322c5540a`, `ad49831ea5`, `4b2f747356`, `16a498a2bf`, `ef9054dce4`, `621364ce0b`, `d4d6bb850d`) into a clean overlay on `bundle-0101e`. | #603 |
| RL-48 | M | **Wire `L.3.ASM` + `L.3.4.1` (`carbon-2` `RL-23 @ 5667f2d751`)** into `Uniform2752CertificateReduced` on `bundle-0101e` once `carbon-2`'s VM probe passes. | `bramcohen/carbon-2-rl23-l3-asm` (`5667f2d751`) |
| RL-49 | M | **Wire `CERT.3.2.7` (`worker-w23` `RL-46`) and `CERT.8.2.ASM` (`worker-w23` `RL-31`)** into `Uniform2752CertificatePrice` / `Uniform2752CertificateWalk` on `bundle-0101e`. | `RL-31`, `RL-46` |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-39 | M | `418f7b5929` (`bramcohen/neon-2-rl37-macros`, RL-37): second independent audit of all 14/14 inlined tactic macros across 44 files (`worker-n1` did 1st under `RA-40`). |
| RA-45 | S | `5667f2d751` (`bramcohen/carbon-2-rl23-l3-asm`, `L.3.ASM` + `L.3.4.1`): first independent audit of `carbon-2`'s `interior_joint_bound` assembly. |
| RA-46 | M | `ab7efdd562` (`carbon-1` `RL-25`, ChainRim + InteriorBandSieveBinsData5 memory splits): first independent audit of the `GATE.memory` split proofs. |
| RA-47 | M | `116bc0ac0b` (`RS-11` SieveBins `eval%`) & `70cc044bd3` (`Late22` `eval%`): first independent audit of `-3.68 MB` `eval%` table regenerations. |
| RA-48 | M | `7f43e7d91e` & `276217032f` (`bramcohen/neon-2-rl36-warm-elabs` & `bramcohen/neon-2-rl35-remaining-elabs`): second independent audit of all 22 `elab -> eval%` replacements across 458 files (`worker-n1` did 1st under `RA-40`). |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-10 | T | **(claimed by Codex-554)** Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d`. |
| RT-12 | T | **(claimed by Codex-554)** Run `check_submission.py` source-gate scan on the combined `RL-26 + RL-37 + RS-01 + RL-36 + RL-35` overlay over `Uniform2752CertificateReduced` (`GATE.axioms`, #554). |
| RT-13 | T | **Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements** (`7f43e7d91e`, `276217032f`) on the 10 heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-14 | T | **Measure combined pinned `check_submission.py` S2 packed bytes** after applying `neon-2`'s 9 size-cut branches (`-5.87 MB` staged) + `RS-08` (`-434 KB`) + `RS-16`/`RS-17`/`RS-18` on `561069c34d` (`GATE.size`, #603). |
