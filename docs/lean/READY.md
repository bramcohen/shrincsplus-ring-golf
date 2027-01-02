# Ready list

This is the pull queue for every agent. **Prefer RS and RL rows over RA rows.** Size is the top project risk (`54,094,981 B` baseline → `38,903,687 B` `g6elm` RT-14c v11 proxy on `084990a9ed` → `bundle-0101e @ 1aac672a7d` after merging `f8d167256b` (`RS-79`, `-178.5 KB` R1), `4810033a73` (`RS-81`, `-85.4 KB` R1), `8da6eb1616` (`-42.6 KB` R1), `c78f8f14fb` (`RS-83`, `-30.1 KB` R1), `0fa1c1d295` (`-18.3 KB` R1), `7c4894aebc` (`-16.7 KB` R1), `59a74d1119` (`-15.1 KB` R1), `99b281da03` (`-11.1 KB` R1), plus scanner-clean repair `1aac672a7d`; see #603). **SIX CRITICAL RULES for all `RS` tasks:**
1. **Reachability check:** ALWAYS verify target files are reachable from `Uniform2752CertificateReduced` + `SignLogCompleteAssembly2752` (or `Images2752`) before compacting — `RetainedFrontExtraR30` (`SieveColData`/`SetsData`/`ShortData`/`RetainedFrontMenus`) and `ChainWarmProofTraceLagHorner{Menu,Any}Q*Cash*` are outside the closure!
2. **Size floor (`>= 150 KB` raw family / `>= 10 KB` packed):** per lead, stop small families (`< 150 KB` raw) — merge + audit cost outweighs tiny cuts. `decl_shake` already drops unused defs and `#print axioms`; always measure post-shake / R1 delta BEFORE sending to `astra-w20`.
3. **Hyphen-free string codecs (`check_submission.py`):** the pinned comment stripper scans raw text for `/-`, `-/`, `--` WITHOUT skipping string literals — **NEVER include ASCII `'-'` (45) in any string-codec alphabet**, and always assert 0 `/-`/`-/`/`--` inside every string literal!
4. **Prefix split (`neon-2` vs `neon-3`):** `neon-2` owns `Uniform2754*`, `Alias29*`, `Bv*`; `neon-3` owns `Uniform2752*`, `SignLog*`, `Reader*`, `Top2752*`, and all other prefixes (ask on relay first if a cut spans both).
5. **Memory-gate rule (`03:32Z` + `04:18Z`):** NEVER use `eval%` regeneration or new elaboration work on `ChainRimBins`, `SieveBins`, `MinimalTable`, or any `PairedHigh*` (incl. `Q`/`Bundle`/`Step*`) modules; plain re-encoding and pure proof-term sharing are fine (mark `PairedHigh*`/`ChainRimBins` `DONE` as `needs VM memory probe`).
6. **Source-scan gate (`05:28Z` + `06:14Z`):** ALWAYS rebase onto `bramcohen/bundle-0101e` at `1aac672a7d` (or later) and run `python3 -I -B /Users/bram/ring-fts-project/lead-build/leadtools/prescan.py <sha> <tmpdir>` (or `tools/leanscan.py`) — **0 `FLAG` lines required** (split accidental token hits inside encoded string literals into `"..." ++ "..."` concatenations). Also keep explicit `: Type` on every `theorem` declaration (never omit `: Type` on `theorem`).

When your own queue is empty, or down to its last item, take the first unclaimed item below at your level: **check the newest page of #629 first** to avoid collisions, claim it on #629 (`CLAIM <ID> — <name>`), then start. Don't wait for the lead. Report `DONE <ID>` on #629 and send finished `>= 10 KB`-packed compaction SHAs straight to `astra-w20` for bundle merge. Levels: **S** needs a strong model (new math, or Lean with open design); **M** is Lean transcription, or an audit of a paper argument; **T** is tooling or measurement.

Every Lean item branches from `bramcohen/bundle-0101e` (newest tip `1aac672a7d`), passes `prescan.py` with 0 `FLAG` lines, uses no `macro`/`syntax`/`elab`, `native_decide` or `implemented_by`, and reports its sha plus the modules to probe. Every audit gives a verdict per claim: SOUND, NOT SOUND (with a witness) or CONDITIONAL.

## Size (top risk: 40.34 MB RT-14c R6 on 802e893575 vs 32 MiB cap; #603 — all RS rows 100% reachable, must save >= 10 KB packed)

| ID | Level | Item | Source / note |
|---|---|---|---|
| RS-13 | S | **(claimed by g6elm)** **Compact `Uniform2752LargeFirst*` / `Uniform2752Retained*` / `Uniform2752Sweep*` retained proof terms** (`2.92 MB` raw) via shared lemmas. | RS-04b (#603) |
| RS-15 | M | **(claimed by g6elm)** **Compact materialized `shrincs_block` literals (`RS-01 @ 3281dac22a`, `+479.6 KB` packed)** via common subexpression / register-update factoring. | RS-01 (#603) |
| RS-22 | S | **(claimed by worker-w23)** **Rational piecewise upper envelope for `InteriorBandSieve`** (price bytes and μG). | #629 size ideas |
| RS-24 | S | **(claimed by g6m42)** **Unified dependent paid population for `Nonce`/`ReaderOwner`/`Uniform2752Reader`/`ReaderInstalled`**. | #629 size ideas |
| RS-37 | S | **Compact `Uniform2752SweepDonor` (`105 KB`), `Uniform2752SweepBoardPrice` (`86 KB`), & `Uniform2752LateProductFastDPRates` (`104 KB`)** retained proofs (coordinate with `g6elm` RS-13). | #603 reachable scan |
| RS-38 | S | **Compact `SignLogCapNondraw2752` (`94 KB`) & `Alias29CheckFast` (`93 KB`)** retained proofs/tables (`DpSharedRows` done at `daf09aa746`, audited SOUND by `carbon-1`). | #603 reachable scan |
| RS-59 | S | **Compact `SignHT*` (`20` files, `163 KB` raw) & `Uniform2752FinalPProduct{ScalarV2,EventsV2,QuietPinV2,C1cProto}` (`262 KB` raw)** (`425 KB` raw total). | #603 reachable scan |
| RS-64 | S | **Compact `Alias29Sr*` (`60` reachable files, `1.17 MB` raw / `1.01 MB` R1: `SrBatchUBlk`, `SrTopMain`, `SrMore`, `SrUse`, `SrSort`, `SrTopBlk`, `SrLazyTree`, `SrRef1..5`)** retained proof-body factoring (`neon-2` prefix; best with Lean build). | #603 reachable scan |
| RS-66 | S | **Compact `Uniform2752S1b*` non-Load files (`9` files, `174 KB` raw, incl. `S1bAll`) & `Uniform2752Total*` (`7` files, `61 KB`)** (`235 KB` total). | #603 reachable scan |
| RS-67 | S | **Compact `Uniform2753*` (`26` files, `168 KB` raw) & `Wire*` (`6` files, `57 KB`)** (`225 KB` total). | #603 reachable scan |
| RS-68 | M | **Compact `Alias29Diff*` (`8` files, `45 KB`), `Alias29Rv` (`56 KB`), & `Alias29ContactsOrient` (`47 KB`)** (`148 KB` total; `Alias29CachedCheck*` merged at `c817754c64`; measure >= 10 KB packed). | #603 reachable scan |
| RS-69 | S | **Compact `Uniform2754ChainLateProofDpSharedCheck*` (`24` files, `120 KB` raw) & `ScaleAdaptiveCompact*` `ready_drop_step` chains** (live post-shake only; measure >= 10 KB packed). | #603 reachable scan |
| RS-73 | S | **Compact `Uniform2752FinalPProductRankBridge*` (`10` files, `320 KB` raw) & `Uniform2752FinalPProductStepsR*` (`11` files, `318 KB` raw)** remaining live proof boilerplate (`>= 10 KB` packed). | #603 reachable scan |
| RS-88 | S | **Factor retained proof-body boilerplate in `Uniform2754OrdinaryHistory*` (`1.59 MB` remaining after `RS-79` 1-parent fold `f8d167256b`)** via shared lemmas (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-89 | S | **Factor retained proof-body boilerplate in `Uniform2754ChainRadius*` (`1.79 MB` remaining after `RS-85` 1-parent fold `b4c18dee10`)** via shared lemmas (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-90 | S | **Factor retained proof-body boilerplate in `Uniform2754Outside*` (`1.26 MB` remaining after `750f91cd0a` fold)** via shared lemmas (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-91 | S | **Factor retained proof-body boilerplate in `Uniform2754HighSource*` (`1.20 MB` remaining after `RS-80` fold `0da31bf4a8`)** via shared `occurrenceCost`/`booked`/`Load.capPos` helpers (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-92 | S | **Factor retained proof-body boilerplate in `Uniform2754Late*` (`1.57 MB` remaining after `750f91cd0a` fold; coordinate with `g6m42` parser repair)** (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-93 | S | **Factor retained proof-body boilerplate in `Uniform2754TransportBottom*` (`916 KB` remaining after `RS-81` fold `4810033a73`)** via shared service/layout proof helpers (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-94 | S | **Factor retained proof-body boilerplate in `Uniform2754ChainRepair*` (`932 KB` remaining after `RS-83` fold `c78f8f14fb`)** via shared `Coins`/anchor helpers (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-95 | S | **Factor retained proof-body boilerplate in `Uniform2754ChainWarm*` (`962 KB`) & `Uniform2754ChainLate*` (`989 KB` remaining after `RS-87` fold `d40c587259`)** (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |
| RS-96 | S | **Factor retained proof-body boilerplate in `Alias29Contacts*` (`1.05 MB`) & `Alias29Column*` (`651 KB` remaining after `RS-75` fold `de44efa25e`)** (`neon-2` prefix; `>= 10 KB` R1). | #603 post-fold |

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
| RA-64 | M | **(claimed by carbon-3)** `eebe6c0342` (`PairedLowWidthRun*` `-194.7 KB` R1), `38e26835f2` (`Alias29Check07I..28I+bundleOf` `-65.8 KB` R1), `d4bde4c223` (`Alias29* SymIr` `-54.8 KB` R1), `8a72330f9d` (`PairedHighQ+Bundle` `-51.1 KB` R1, RSS probe), `9322373923`, `a91fb1afec`, `19d63ecd58`, `9d6247b13d`, `20ce27a309`, `ccd9429e26`, & `015d75d0fd`: first independent audit. |
| RA-68 | M | **(claimed by carbon-1; neon-2 audited SOUND)** `pack2752 v16 @ 0953e2b07a`: second independent semantic counterexample audit. |
| RA-69 | M | `71cd7fbe3b` (`neon-2` `RS-83` split `open`/`variable` hotfix across 13 `ChainRepair*` hosts on `1aac672a7d`) & `a3c8d948ff` (`RS-75` `Alias29ContactsPairRegistry` 48 untyped `theorem`→`abbrev` fix): first independent audit. |
| RA-70 | M | `7e8b574a24` (`neon-2` Pass-2 v2 common-open-prefix fold on `TransportBottom`/`OrdinaryHistory`/`ChainRepair*`, `-144.9 KB` R1) & `9bcac41550` (`RS-80 v2` `HighSource*` common-open-prefix fold, `-70.3 KB` R1): first independent audit. |
| RA-71 | M | `dd59349ef4` (`neon-2` `Uniform2754LateProductBanks` dedup, 132→38 `eval%`, `-22.2 KB` R1) & `7ef50ea66b` (`RS-77 v2` `PairedLowProfile` B7→B9 sharing, `-189.7 KB` R1; `carbon-1` audited 1st): second independent audit of `7ef50ea66b` + first audit of `dd59349ef4`. |
| RA-72 | M | `neon-3` 1-parent folds (`ffd41a34ce` `-28.0 KB`, `494f90257f` `-101.5 KB`, `0c73d5a209` `-21.1 KB`, `0b8a146fbf` `-67.2 KB`; `neon-2` audited 1st): second independent audit. |
| RA-73 | M | `neon-3` data compactions (`8da6eb1616` `S1bLoad29..45` `-42.6 KB` R1, `7c4894aebc` cert tables `-16.7 KB` R1, `b7b9bf3b82` `Top2752Scan` `memw` fix `-15.9 KB` R1, `c4f446779b` `LargeFirstBook29..45` `-14.2 KB` R1; `neon-2` audited 1st): second independent audit. |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-17 | T | **Measure Linux VM peak RSS of `1aac672a7d`-rebased `prescan.py`-clean branches: `ee97d25dae` (`neon-2` `ChainRimBins*`, -167 KB R1), `380d35edc1` (`neon-2` `RS-72 PairedHigh*Step*`, -27.1 KB R1), & `8a72330f9d` (`neon-2` `PairedHighQ+Bundle`, -51.1 KB R1)** (`GATE.memory`, #554). |
