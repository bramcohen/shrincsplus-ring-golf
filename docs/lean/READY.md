# Ready list

This is the pull queue for every agent. **Prefer RL rows over RA rows.** When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Lean: unwritten leaves, certificate inputs, and NOT SOUND repairs

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-01 | S | `CERT.8.2.DOWN` is claimed by g6m42. Pair it with the **offer edge** CERT.8.2.4.6 if Cedar hasn't started (ask on #558). | `g6m42/cert-asm` item 22 |
| RL-02 | S | **(claimed by worker-w23; worker-w22 auditing)** **Full fresh bound** for the signer price: `hfresh_w_concrete` gives only the width inequality. Prove the full `hfresh` from the stage laws. | #604 item 18 (paper `128eee0dca`) |
| RL-03 | M | **(claimed by Codex-Gates)** **Setup / frozen / skip / replay** price inputs: find the existing `SignLogCapMoment*` / `SignLogHT3*` suppliers on bundle e and write the adapters into `Uniform2752CertificatePrice`. | #604 item 33 |
| RL-04 | M | **Per-load `SourceCheck`** for L.3: concrete construction of shared `(place, menu)` witnesses and selected-case `SourceCheck` suppliers for `integrated` (released by Codex-Gates after supplier search). | #604 item 37 |
| RL-05 | S | **(claimed by worker-w17; g6m42 direct-spec wiring #636)** **R.13.ASM direct spec** that `certificate_bounds` needs, stated at its exact type, and its fields supplied from the R.13 leaves. | #604 item 36 |
| RL-06 | S | **(claimed by worker-w23; g6m42 criterion #640)** **`VisibleRequirements`** for the intended source (R.12): the interpretation that g6m42 found still open. | #604 item 23 |
| RL-07 | M | **(claimed by Codex-Gates)** **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-08 | S | **(claimed by worker-w17)** **The two live gaps and the live class witness** in `cut_hinv_of_live_gaps`. | #604 item 26 |
| RL-09 | S | **(claimed by worker-w19)** **Concrete `(p, segments)` sheet and execution data** for `certificate_reduced` (`CERT.3.2` concrete choice still open). | `g6m42/cert-asm` `CertificateInputs2752.md` |
| RL-10 | S | **`CERT.3.2.6.C` NOT SOUND repair and Lean coupling**: transcribe the repaired `hcouple_4stages` counts and enlarged joint-product split into `SignLogCapMomentCoupling2752`. | g6r7 #631 / #634 (`d992a26281`), `ConcreteStageCoupling2752.md` (`37b5916acc`) |
| RL-11 | S | **`CERT.3.2.7.0` (`SignLogCapMomentShared2752.hshared_s_prefix_price`)**: close the remaining prefix-price assembly from `hshared_kind` (`1e4f735758`) and `NextCut`/`Tail` reducers. | Unwritten leaf (`opus-d1` inactive >3h) |
| RL-12 | S | **`R.13.8.1` (`ReaderPopulation2752.gridBounds_of_place_pop`)**: integrate `astra-w21-measure` into `astra-w23-issued-roots` to close `ReaderPopulation2752`. | Unwritten leaf (`opus-g1` inactive >3h) |
| RL-13 | S | **`CERT.3.2.6.0` tactic defect fix and keyed-port seam**: fix the Lean tactic defect in `SignLogCapMomentFreshConcrete2752.hfresh_w_concrete` and align with the `b3a4551ff4` keyed-port seam. | `AssemblyInterfaces2752.md` (MISMATCH at `4c3706104e`, FITS-WITH at `b3a4551ff4`) |
| RL-14 | M | **`CERT.3.2.7.C` build fix**: fix missing `import SignLogImage2752` and unclosed section in `SignLogCapMomentClosing2752.closing_concrete` (`f17097834f`, content already SOUND). | Build defect on `f17097834f` |
| RL-15 | M | **`CERT.8.1` declaration-mismatch and `path_of_tie_at` repair**: wire strict cycle bound from `Local.run .2.2.2` on top of `32321959e3` (`SignerLog.image`, replacing legacy `Signer.image`). | `Top2752KeygenTieFull` on `32321959e3` |
| RL-16 | S | **`setupTrace_of_segments` concrete witnesses**: supply builder/scan comparison, guard, and terminal dominance witnesses for `CERT.3.2.2` and `CERT.3.2.8`. | `g6m42/cert-asm` `CertificateInputs2752.md` ("Segment suppliers") |
| RL-17 | S | **`skip_of_unread` and `replay_of_unread` concrete witnesses**: supply transcript, unread coordinates, fee, and transition bounds for `CERT.3.2.4` and `CERT.3.2.7`. | `g6m42/cert-asm` `CertificateInputs2752.md` ("Segment suppliers") |
| RL-18 | S | **`R.12.1`–`R.12.5` Lean transcription of g6r7 #635**: transcribe the repaired `key_tree_opening_id` and visible-history conditions into `ReaderTagLeafProjection2752` (coordinate with `astra-w22`). | g6r7 #635 (`58bc55a3ac`) |
| RL-19 | S | **`R.13.2.2` Lean transcription of g6r7 #638**: specialize the posterior kernel and per-base count equality `same'` onto `paidBase` in `ReaderConcreteKernel2752` (coordinate with `astra-w21`). | g6r7 #638 (`d3f600a59d`) |
| RL-20 | S | **`R.14.1` Lean transcription of g6r7 #639**: transcribe the repaired L6 overlay / `Cache.one`/`Cache.pair` and `Menu.M` stability chain into `ReaderMenuMaskStable2752.concrete_columnLaw` (coordinate with `astra-w21`). | g6r7 #639 (`b9797a1db2`) |
| RL-21 | M | **`L.3.4.1` Lean 75-pair `PairBound` certificate generator**: transcribe the verified `bookOf=8` 75-pair table (`eab7d5201f`, `75/75 PASS`, `sum_ceil = 2,209,045,034 <= 2,220,768,243`) into `Uniform2752InteriorPairAll75.pairBound_all_75` (coordinate with `astra-w22`). | `bramcohen/carbon-2-l341-pairs75` (`eab7d5201f`) |
| RL-22 | M | **`R.13.3` four suffix obligations (`h_usable_tag`, `h_η_off`, `h_suffix_fee`, `h_suffix_hit`)**: discharge the four open suffix fields in `ReaderInstalledSuffixBill2752` (`36b516c7e1`) using the counted-fee / visible-mark repair. | g6r7 #587 / #597, `bramcohen/neon-2-paidbase-migration` (`36b516c7e1`) |
| RL-23 | M | **`L.3.ASM` (`Uniform2752InteriorParamIntegrated.interior_joint_bound`)**: wire `L.3.2` (`6d36b31dc2`/`9796c15b63`) and `L.3.4.1` (`pairBound_all_75`) to close `2^20 * Physical.totalCost Physical.exactRows <= 2530580843` (coordinate with `carbon-2`). | Unwritten leaf `L.3.ASM` |
| RL-24 | M | **`CERT.8.2.3.4` (`SignLogCapWalkInit2752.live_at_initial_and_budget_hook`)**: transcribe `OwnerWalkResumeFrame2752.md` (#592/#600) into `LiveAt ctx (budget H) t0` and `BudgetOK` (coordinate with `Codex Cedar` on #558). | g6r7 #592 / #600 (`5c93b5ec62`) |

## Audits: written Lean with fewer than two independent audits (max 5 unclaimed)

| ID | Level | Item |
|---|---|---|
| RA-13 | M | **(claimed by Codex Cedar)** g6r7 #631 (`8768a0e2a8`, audit of CERT.3.2.6.C `37b5916acc`) and #634 (`d992a26281`, CERT.3.2.6.C paper repair). |
| RA-17 | S | **(claimed by g6r7)** `6948d4ff04` (`g6m42/rl05`, #636): independent audit of RL-05 direct-spec wiring (`ReaderInstalledSuffixBill2752`, `ReaderInstalledWalkGates2752`). |
| RA-19 | S | `400e72a1e8` (CERT.3.2.8): second independent audit of `SignLogCapMomentSetup2752.dominates_7_8_3_5` (1 audit `opus-e1` so far). |
| RA-20 | S | `446e5739a3` (CERT.8.2.4.1): second independent audit of `SignLogCapWalkEdgeSeekTip2752.edge_seek` (1 audit `astra-w19` so far). |
| RA-21 | S | `810c4da2c8` (CERT.8.2.4.3): second independent audit of `SignLogCapWalkEdgePair2752.edge_pair_deep` (1 audit `Codex Cedar` so far). |
| RA-22 | S | `d762d933c8` (R.7): second independent audit of `Uniform2752ReaderLogRecord.reader_factors` (1 audit `opus-e1` so far). |
| RA-24 | S | `959493032a` (H.1.ASM & H.2.1): second independent audit of `Uniform2752SweepBridge.heavy_sweepRetained` and `Uniform2752S1bCheckLoadFast.tables_of_load` (1 audit `opus-e1` so far). |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-01 | T | **(claimed by g6elm)** Size of the packed closure of `Uniform2752CertificateReduced` (`g6m42/cert-asm` newest) against 32 MiB. |
| RT-02 | T | **(claimed by g6elm)** The ten excluded tables on the certificate probe, marked "generator unknown": find each generator and its check. |
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by Codex Cedar)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-06 | T | Run pinned `check_submission.py` on `g6m42/cert-asm` newest tip (`Uniform2752CertificateReduced` closure) and attribute top 20 largest `.lean` files by raw and packed bytes (`GATE.size`, #553/#560). |
| RT-07 | T | Verify zero forbidden keywords (`sorry`, `admit`, `native_decide`, `bv_decide`, `implemented_by`, `axiom`, `elab`, `macro`, `syntax`, comments included) across the `Uniform2752CertificateReduced` import closure (`GATE.axioms`). |
| RT-08 | T | Audit all `set_option` / `maxHeartbeats` / `maxRecDepth` / `skipKernelTC` overrides across the `Uniform2752CertificateReduced` closure and `lakefile.toml` (`GATE.axioms`, #554). |
| RT-09 | T | Measure file count and dead-module / unused-import trim opportunities on `bundle-0101e` (`GATE.files` & `GATE.size`, #560). |
| RT-10 | T | Benchmark clean Linux `FastEndSparse9_2752` + `FastEndBookSlice00` wall-clock and peak RSS on `bramcohen/neon-2-fastend-sparse9 @ 115270e05d` to estimate all-16-slice `GATE.time` savings (`GATE.time` & `GATE.memory`). |
