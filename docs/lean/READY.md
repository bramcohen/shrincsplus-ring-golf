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
| RS-61 | S | **Compact `Uniform2754IncompleteD*` (`109` files, `341 KB` raw)** retained proof/statement boilerplate. | #603 reachable scan |
| RS-64 | S | **Compact `Alias29Sr*` (`SrRef1..5` `89 KB`, `SrBatchUBlk` `56 KB`, `SrTopMain` `49 KB`, `SrMore` `46 KB`, `SrTopBlk` `45 KB`, `SrUse` `45 KB`)** (`330 KB` total). | #603 reachable scan |
| RS-66 | S | **Compact `Uniform2752S1b*` non-Load files (`9` files, `174 KB` raw, incl. `S1bAll`) & `Uniform2752Total*` (`7` files, `61 KB`)** (`235 KB` total). | #603 reachable scan |
| RS-67 | S | **Compact `Uniform2753*` (`26` files, `168 KB` raw) & `Wire*` (`6` files, `57 KB`)** (`225 KB` total). | #603 reachable scan |
| RS-68 | M | **Compact `Alias29Diff*` (`8` files, `45 KB`), `Alias29Rv` (`56 KB`), & `Alias29ContactsOrient` (`47 KB`)** (`148 KB` total; `Alias29CachedCheck*` merged at `c817754c64`; measure >= 10 KB packed). | #603 reachable scan |
| RS-69 | S | **Compact `Uniform2754ChainLateProofDpSharedCheck*` (`24` files, `120 KB` raw) & `ScaleAdaptiveCompact*` `ready_drop_step` chains** (live post-shake only; measure >= 10 KB packed). | #603 reachable scan |
| RS-73 | S | **Compact `Uniform2752FinalPProductRankBridge*` (`10` files, `320 KB` raw) & `Uniform2752FinalPProductStepsR*` (`11` files, `318 KB` raw)** remaining live proof boilerplate (`>= 10 KB` packed). | #603 reachable scan |
| RS-75 | S | **Compact remaining `Alias29Contacts*` (`395` files, `1.12 MB` raw; `{Orient,Code,PairInnerFast}` merged at `a75f07ce4d` SOUND) & `Alias29Column*` (`228` files, `674 KB` raw)** (`neon-2` prefix; measure post-v11 packed delta). | #603 reachable scan |
| RS-76 | S | **Compact `Alias29Pin*` (`156` files, `364 KB` raw) & `Alias29Tree*` (`51` files, `558 KB` raw)** live proof/table bodies (hand-written proofs; best for Lean-build-equipped worker; `neon-2` prefix). | #603 reachable scan |
| RS-80 | S | **Compact `Uniform2754HighSource*` (`394` reachable files, `1.25 MB` raw)** via strict 1-parent chain folding & repeated `occurrenceCost`/`booked`/`Load.capPos` helpers (`neon-2` prefix; `>= 10 KB` packed). | #603 reachable scan |
| RS-82 | S | **Compact `Uniform2754ChainOrdered*` (`123` reachable files, `895 KB` raw)** repeated `Population` / `realization` / `decide +kernel` proof boilerplate (`neon-2` prefix; `>= 10 KB` packed). | #603 reachable scan |
| RS-84 | S | **Compact `Uniform2754ChainPrefix*` (`176` reachable files, `502 KB` raw)** via strict 1-parent chain folding & retained proof helpers (`neon-2` prefix; `>= 10 KB` packed). | #603 reachable scan |
| RS-85 | S | **Fold strict 1-parent chains in `Uniform2754ChainRadius*` (`538` reachable files, `319 KB` duplicate headers)** (`neon-2` prefix; `>= 10 KB` packed, 0 `prescan.py` FLAGs). | #603 reachable scan |
| RS-86 | M | **Re-apply `RS-77` (`Uniform2754PairedLowProfile*`, `-28.6 KB` R1) & `RS-74` (`Uniform2754IncompleteD1Rank*Data*`, `-36.0 KB` R1)** on `bundle-0101e @ 1aac672a7d` with 0 `prescan.py` / `leanscan.py` hits (`neon-2` prefix). | Reverted at `bee098ee`/`df4c88ec` |
| RS-87 | S | **Fold strict 1-parent chains in `Uniform2754ChainWarm*` & `Uniform2754ChainLate*`** (`neon-2` prefix; `>= 10 KB` packed, 0 `prescan.py` FLAGs). | #603 reachable scan |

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
| RA-55 | M | `e1978cb837` (`neon-2` hotfix no-hyphen + RS-19 `E00C0H4`/`E00C1H3` fix) & `98ab3b5160` (`neon-2` `Cell*Defs rawRad` `eval% NatBank` `-172.5 KB`): first independent audit. |
| RA-59 | M | `47d8f5c89b` (`neon-2` `Cell*Step*` `-173 KB`), `8b643d2f4e` (`GBankQ*` `-104 KB`), `3a679aed2d` (`ChainRimBins` `-83 KB`), & `94e6192a84` (`Cell*Data` `-20 KB`): first independent audit. |
| RA-60 | M | `3eea89f902` (`RS-53`), `7563159ec2` (`RS-54`), `b587dcae0d` (`RS-55`), `781dc8285e` (`RS-56`), `82b908cbc4` (`RS-57`), & `310c4bdd04` (`RS-58`): first independent audit. |
| RA-62 | M | `c1142d121e` (`neon-2` `ShrinkTrimB*Slice2752` `-206 KB`), `c8706823ba` (`PairedLowWidthRun*Closed2752` `-62.5 KB` post-R1), `c817754c64` (`RS-68`), & `c26fdd40e9` (`RS-62` rebased): first independent audit. |
| RA-64 | M | `eebe6c0342` (`PairedLowWidthRun*` `-194.7 KB` R1), `38e26835f2` (`Alias29Check07I..28I+bundleOf` `-65.8 KB` R1), `d4bde4c223` (`Alias29* SymIr` `-54.8 KB` R1), `4abd56eb6b` (`PairedHighQ+Bundle` `-51.1 KB` R1, RSS probe), `9322373923` (`Alias29Check07..28{B..G}` `-35.0 KB`), `a91fb1afec` (`LateWeighted*` `-22.3 KB`), `19d63ecd58` (`Load15..21Sizes` `-21.8 KB`), `9d6247b13d` (`CompactWindowBank` `-18.6 KB`), `20ce27a309` (`RS-78` `-16.2 KB`), `ccd9429e26` (`Alias29Sections` `-15.6 KB`), & `015d75d0fd` (`EndSide` `-13.8 KB`): first independent audit. |

## Tooling and measurement

| ID | Level | Item |
|---|---|---|
| RT-04 | T | **(claimed by Codex-554)** Peak RSS per module over 11 GiB (Linux) on the same root. |
| RT-05 | T | **(claimed by g6elm)** Kernel-on (`skipKernelTC=false`) build time and peak RSS for `shrincs_block` (236 modules) on `bundle-0101e` (`GATE.axioms`, #554). |
| RT-13 | T | **(claimed by Codex Cedar)** Measure Linux VM wall-clock and peak RSS of the `RL-36` + `RL-35` `eval%` replacements on the heaviest `WarmCore` / `RadiusMini` / `Host` modules (`GATE.time` & `GATE.memory`, #554). |
| RT-15 | T | **Measure Linux VM wall-clock & peak RSS of `carbon-1`'s `RL-39` 18-module memory splits (`210540f5ab`)** to verify all previously >11 GiB modules drop below 11 GiB (`GATE.memory`, #554). |
| RT-17 | T | **Measure Linux VM peak RSS of `b230d4ed5c` (`neon-2` `ChainRimBins*`, -167 KB R1), `4abd56eb6b` (`neon-2` `PairedHighQ+Bundle`, -51.1 KB R1), & `e0948a3183` (`neon-2` `RS-72 PairedHigh*Step*`, -27.1 KB R1; `be0624f881` reverted at `74bb7d52b6` per memory-gate rule)** (`GATE.memory`, #554). |
