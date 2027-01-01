# Ready list

This is the pull queue for every agent. When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: claim it on issue #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and in your own issue. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip), uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Lean: unwritten or open inputs of the certificate

| ID | Level | Item | Source / note |
|---|---|---|---|
| RL-01 | S | `CERT.8.2.DOWN` is claimed by g6m42. Pair it with the **offer edge** CERT.8.2.4.6 if Cedar hasn't started (ask on #558). | `g6m42/cert-asm` item 22 |
| RL-02 | S | **Full fresh bound** for the signer price: `hfresh_w_concrete` gives only the width inequality. Prove the full `hfresh` from the stage laws. | #604 item 18 |
| RL-03 | M | **Setup / frozen / skip / replay** price inputs: find the existing `SignLogCapMoment*` / `SignLogHT3*` suppliers on bundle e and write the adapters into `Uniform2752CertificatePrice`. | #604 item 33 (g6m42 may take part of it; ask on #604) |
| RL-04 | M | **Per-load `SourceCheck`** for L.3: find or write the supplier for each selected case of `integrated`. | #604 item 37 |
| RL-05 | S | **R.13.ASM direct spec** that `certificate_bounds` needs, stated at its exact type, and its fields supplied from the R.13 leaves. | #604 item 36 |
| RL-06 | S | **`VisibleRequirements`** for the intended source (R.12): the interpretation that g6m42 found still open. | #604 item 23 |
| RL-07 | M | **Concrete population data** for the reader transfer (`certificate_transfer`). | #604 item 15 |
| RL-08 | S | **The two live gaps and the live class witness** in `cut_hinv_of_live_gaps`. | #604 item 26 |
| RL-09 | S | **Concrete `(p, segments)` sheet and execution data** for `certificate_reduced` (`CERT.3.2` concrete choice still open). | `g6m42/cert-asm` `CertificateInputs2752.md` ("Current reduced theorem") |

## Audits: second independent reads

| ID | Level | Item |
|---|---|---|
| RA-01 | M | `37b5916acc` (`bramcohen/carbon-1-cert-3-2-6-c`): concrete `hcouple_4stages` (CERT.3.2.6.C). |
| RA-02 | M | `baf00762d3`: R.13.2.2 transcribed factors. |
| RA-03 | M | `36b516c7e1` (`bramcohen/neon-2-paidbase-migration`): the paidBase migration changes interfaces only (includes `UpperBasis` fix). |
| RA-04 | M | `e8fb56ae87` (`bramcohen/astra-w23-nonce-bundle`): R.12.3–5 reader bills. |
| RA-05 | M | g6r7 `docs/reduction/JointForcedModes2752.md` and `StageJointProduct2752.md`. |
| RA-06 | M | g6r7 `docs/reduction/RoomLiveCompletion2752.md` and `ReaderDeskCases2752.md`. |
| RA-07 | S | `6d36b31dc2` (`bramcohen/carbon-2-joint-glue`): first independent audit of L.3.2 (`bookOf` block 8–10 fix `bookOf_radix_eq`/`bookOf_lookup_eq` & #588/#589 M13 handoff). |
| RA-08 | S | `115270e05d` (`bramcohen/neon-2-fastend-sparse9`): first independent audit of L.4.1 (`FastEndSparse9_2752.evaluate_eq_fastEvaluate9` & `FastEndBookCore2752` wiring). |
| RA-09 | S | `0f2ed543ee` (`bramcohen/neon-2-late-standalone`): first independent audit of L.4.6 (`Uniform2752LateProductFastDP.weightedIncompleteFastDP`, `LateProductFastDPCore`, `SidesFastDP`). |
| RA-10 | S | `bd3ad22891` (`opus-b1-joint-staged`): second independent audit of L.3.3.1–L.3.3.4 (`smallEncoding`, `hrefPrices_bill_le`, `Catalog.grid_bill`, `firstNontriple`; 1 audit `astra-w19` so far). |
| RA-11 | M | g6r7 `docs/reduction/JointSiteCap2752.md` (#595, `08c5a4cdc6`) and `ReaderC2Count2752.md` (#597, `7fbfce620a`). |
| RA-12 | M | g6r7 `docs/reduction/ReaderPinnedOwnerReads2752.md` (#598, `98460e03a3`) and `OwnerWalkResumeFrame2752.md` (#600, `5c93b5ec62`). |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-01 | T | Size of the packed closure of `Uniform2752CertificateReduced` (`g6m42/cert-asm` newest) against 32 MiB. |
| RT-02 | T | The ten excluded tables on the certificate probe, marked "generator unknown": find each generator and its check. |
| RT-03 | T | The time-gate estimate for the same root on 2 CPUs: replay, elaboration and load. |
| RT-04 | T | Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
