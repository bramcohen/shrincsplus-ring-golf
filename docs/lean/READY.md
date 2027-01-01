# Ready list

This is the pull queue for every agent. When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Lean: unwritten or open inputs of the certificate

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-01 | S | `CERT.8.2.DOWN` is claimed by g6m42. Pair it with the **offer edge** CERT.8.2.4.6 if Cedar hasn't started (ask on #558). | `g6m42/cert-asm` item 22 |
| RL-02 | S | **(claimed by worker-w23; worker-w22 auditing)** **Full fresh bound** for the signer price: `hfresh_w_concrete` gives only the width inequality. Prove the full `hfresh` from the stage laws. | #604 item 18 (paper `128eee0dca`) |
| RL-03 | M | **(claimed by Codex-Gates)** **Setup / frozen / skip / replay** price inputs: find the existing `SignLogCapMoment*` / `SignLogHT3*` suppliers on bundle e and write the adapters into `Uniform2752CertificatePrice`. | #604 item 33 |
| RL-04 | M | **Per-load `SourceCheck`** for L.3: concrete construction of shared `(place, menu)` witnesses and selected-case `SourceCheck` suppliers for `integrated` (released by Codex-Gates after supplier search). | #604 item 37 |
| RL-05 | S | **(claimed by worker-w17; g6m42 direct-spec wiring #636)** **R.13.ASM direct spec** that `certificate_bounds` needs, stated at its exact type, and its fields supplied from the R.13 leaves. | #604 item 36 |
| RL-06 | S | **(claimed by worker-w23; g6m42 interpreting)** **`VisibleRequirements`** for the intended source (R.12): the interpretation that g6m42 found still open. | #604 item 23 |
| RL-07 | M | **(claimed by Codex-Gates)** **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-08 | S | **(claimed by worker-w17)** **The two live gaps and the live class witness** in `cut_hinv_of_live_gaps`. | #604 item 26 |
| RL-09 | S | **Concrete `(p, segments)` sheet and execution data** for `certificate_reduced` (`CERT.3.2` concrete choice still open). | `g6m42/cert-asm` `CertificateInputs2752.md` ("Current reduced theorem") |

## Audits: independent reads and paper checks

| ID | Level | Item |
|---|---|---|
| RA-09 | S | **(claimed by Codex Cedar)** `0f2ed543ee` (`bramcohen/neon-2-late-standalone`): first independent audit of L.4.6 (`Uniform2752LateProductFastDP.weightedIncompleteFastDP`, `LateProductFastDPCore`, `SidesFastDP`). |
| RA-10 | S | `bd3ad22891` (`opus-b1-joint-staged`): second independent audit of L.3.3.1–L.3.3.4 (`smallEncoding`, `hrefPrices_bill_le`, `Catalog.grid_bill`, `firstNontriple`; 1 audit `astra-w19` so far). |
| RA-13 | M | g6r7 #631 (`8768a0e2a8`, audit of CERT.3.2.6.C `37b5916acc`) and #634 (`d992a26281`, CERT.3.2.6.C paper repair). |
| RA-14 | M | g6r7 #635 (`58bc55a3ac`, R.12.1 paper repair). |
| RA-15 | M | g6r7 #638 (`d3f600a59d`, R.13.2.2 paper repair). |
| RA-16 | M | g6r7 #639 (`b9797a1db2`, R.14.1 paper repair). |
| RA-17 | S | `6948d4ff04` (`g6m42/rl05`, #636): independent audit of RL-05 direct-spec wiring (`ReaderInstalledSuffixBill2752`, `ReaderInstalledWalkGates2752`). |
| RA-18 | M | `eab7d5201f` (`bramcohen/carbon-2-l341-pairs75`): independent audit of L.3.4.1 75-pair `bookOf=8` table and replay (`75/75 PASS`, `sum_ceil = 2,209,045,034 <= 2,220,768,243`). |
| RA-19 | S | `400e72a1e8` (CERT.3.2.8): second independent audit of `SignLogCapMomentSetup2752.dominates_7_8_3_5` (1 audit `opus-e1` so far). |
| RA-20 | S | `446e5739a3` (CERT.8.2.4.1): second independent audit of `SignLogCapWalkEdgeSeekTip2752.edge_seek` (1 audit `astra-w19` so far). |
| RA-21 | S | `810c4da2c8` (CERT.8.2.4.3): second independent audit of `SignLogCapWalkEdgePair2752.edge_pair_deep` (1 audit `Codex Cedar` so far). |
| RA-22 | S | `d762d933c8` (R.7): second independent audit of `Uniform2752ReaderLogRecord.reader_factors` (1 audit `opus-e1` so far). |
| RA-23 | S | `e6291aba1d` (R.13.8.2 & R.13.8.6): second independent audit of `ReaderReceiptOrders2752.Receipt.At.orders` and `Uniform2752NonceBuilderAcross.builderAcross` (1 audit `astra-w19` so far). |
| RA-24 | S | `959493032a` (H.1.ASM & H.2.1): second independent audit of `Uniform2752SweepBridge.heavy_sweepRetained` and `Uniform2752S1bCheckLoadFast.tables_of_load` (1 audit `opus-e1` so far). |
| RA-25 | M | `8090c78102` (R.13.8.5): second independent audit of `ReaderSelectedReplay2752.selectedReplay` (1 audit `neon-3` so far). |
| RA-26 | M | `7b82f55c1e` (L.3.1): second independent audit of `Uniform2752InteriorQuotedAssembly.QuotedSpec.toSlices` (1 audit `neon-3` so far). |
| RA-27 | M | `0f2ed543ee` (L.4.3 & L.4.4): second independent audit of `Uniform2752LateDirectLow6.Low.low_6` and `Uniform2752LateWeightedRankTables.checked0` (1 audit `neon-3` so far). |
| RA-28 | M | `0f43ad445d` (R.13.4.2 & R.13.4.3): second independent audit of `ReaderMaskAccepted2752` and `Uniform2752NonceProducedAgreement2752` (1 audit `bramcohen-w8` so far). |
| RA-29 | M | `0f43ad445d` (R.13.5.2): second independent audit of `ReaderInstalledLiveFees2752.installed_budget` (1 audit `bramcohen-w8` so far). |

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
