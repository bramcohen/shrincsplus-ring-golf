# Full-Scope Source Size and File-Count Sheet (2,752 Bytes)

Base revision: `origin/main` at `392d492523`, anchored on `bramcohen/carbon-3-int3-signer` at `1e149563989056e0a122bc10000cb6e5429d3346`.
Limits (`verifier/verify.py`, `docs/reduction/PackageLimits2752.md`): **`33,554,432` B (`32.000` MiB)** total source bytes, **`8,388,608` B (`8.000` MiB)** max single file, **`1,000` entries** (files + directories; `3` fixed entries `claim.json`, `Solution.lean`, `ShrincsGolfCandidate/`, leaving `997` flat `.lean` files).
Units: `1 MB = 1,000,000 B`, `1 MiB = 1,048,576 B`. Every figure is explicitly marked **`[measured]`** (direct `tools/build.py --source-size` or exact `src/*.lean` import-graph closure over git trees) or **`[estimated]`**.

---

## 1. Executive Summary

| Metric (after all planned cuts + `astra-w21-minsyntax` + `ReaderPack`) | Low | Central | High | Venue Limit | Central Margin | Status |
|---|---:|---:|---:|---:|---:|---|
| **Packed source bytes** | **41.1 MB** (`39.2` MiB) `[est.]` | **49.7 MB** (`47.4` MiB) `[est.]` | **61.8 MB** (`58.9` MiB) `[est.]` | **33.55 MB** (`32.00` MiB) | **`+16.1 MB` (`+15.4` MiB) OVER** | **FAILS** (needs extra cuts, §4) |
| **Filesystem entries** | **703** `[est.]` | **820** `[est.]` | **903** `[est.]` | **1,000** | **`-180` entries under** | **CLEARS** |
| **Max single file** | `< 1.0` MiB `[est.]` | `< 1.5` MiB `[est.]` | `< 2.0` MiB `[est.]` | **8.00 MiB** | **`> 6.0` MiB under** | **CLEARS** |

**Bottom line:** File count clears `1,000` comfortably under two-tier `ReaderPack41` (`Pack41-Safe`, Mode S2), but **source bytes do NOT clear `32` MiB** on the planned cuts + `astra-w21-minsyntax` alone (`49.7` MB central, `+16.1` MB over; even the low endpoint `41.1` MB is `+7.5` MB over). Closing the gap with margin requires **`B3b` AST-safe token compression** (`-13.5` MB central) plus **`LateDirect` full decoupling** (`-5.5` MB central), which together bring central to **`~30.7` MB (`29.3` MiB)** (`~24.7` MB / `23.6` MiB with `FinalPProduct` + `Heavy S1b` table packing).

---

## 2. Pre-Cut Full-Scope Supplier Union

Direct `tools/build.py --source-size` on `bramcohen/carbon-3-int3-signer` (`1e14956398`):
* `SignLogCompleteAssembly2752`: **`11,293` entries (`11,287` files, `6` dirs), `66,889,919` B (`63.791` MiB), largest file `1,917,126` B (`Uniform2754RimArithmeticEndExact78Closed2752`)** `[measured]`.
* (`Uniform2752FinalAssembly2752` alone: `8,966` files, `53,968,289` B `[measured]`; `SignLogOwnerComplete2752` alone: `11,191` files, `66,447,184` B `[measured]`.)

Deduplicated incremental union over `1e14956398` (exact `src/*.lean` import closure matching `tools/build.py --source-size` to the byte):

| # | Supplier / Obligation | Branch / Ref | Standalone Closure | Incremental Files | Incremental Bytes (B) | Basis |
|---|---|---|---:|---:|---:|---|
| 0 | Base + Signer A5 + Certificate (`SignLogCompleteAssembly2752`) | `bramcohen/carbon-3-int3-signer` (`1e14956398`) | `11,287f` / `66.89` MB | `+11,287` | `+66,889,919` | `[measured]` |
| 1 | Low `6.1` (`rows`, `terminal`: `SourceLowBridge2752`) | `bramcohen/neon-2-low-rows-terminal` (`cdf7a384e1`) | `8,012f` / `35.81` MB | `+1,531` | `+5,163,709` | `[measured]` |
| 2 | Low `6.2` (`joint`: `Uniform2752InteriorJoint*`) | `bramcohen/neon-1-joint-prefix` (`d40fad05ed`) | `5,469f` / `22.20` MB | `+528` | `+2,628,058` | `[measured]` |
| 3a | Low `6.3` (`late`, pre-cut: `LateDirectChecked`) | `origin/main` (`392d492523`) | `7,457f` / `29.72` MB | `+2,687` | `+11,215,844` | `[measured]` |
| 3b | Low `6.3` (`late`, pre-cut: `DpIncompleteClosed`) | `origin/main` (`392d492523`) | `7,810f` / `29.50` MB | `+607` | `+4,501,647` | `[measured]` |
| 4 | Heavy `3.1` (`Sweep{16,32,64}Ready2752`) | `bramcohen/neon-1-Sweep{16,32,64}Ready2752` | `1,757f` / `7.46` MB | `+3` | `+378,147` | `[measured]` |
| 5 | Heavy `3.4` (`HeavyFinalDate2752`) | `bramcohen/neon-1-heavy-finaldate` (`34c9d2a86f`) | `4,254f` / `15.74` MB | `+403` | `+1,646,069` | `[measured]` |
| 6 | Heavy `3.2/3.3` (`S1b` `Uniform2752RetainedFrontUnivMenuAll`, replacing `29.28` MB `(1,29)` exit-split cone) | `bramcohen/neon-1-heavy-s1b` (`2e6b1b91ab`) | `81f` / `5.97` MB | `+77` | `+5,951,541` | `[measured]` |
| 7 | Reader `1.1` (`neon-2-reader-partial` `+45f/+367KB`, `astra-w22-nonce` `+704f/+2.59MB`, `astra-w17-reader-calls` `+35f/+98KB`, `astra-w21-measure` `+4f/+14KB`) | `cdb84ff76b` + `astra-w22-nonce` + `w17-reader-calls` + `w21-measure` | — | `+788` | `+3,065,522` | `[measured]` |
| 8 | W12 (`SignLogCapCutoff2752` / `SignLogSignSheet2752`) | `bramcohen/astra-w19-signsheet-w12` | `206f` / `1.09` MB | `+4` | `+28,103` | `[measured]` |
| — | **Measured Written-Supplier Union Subtotal** | — | — | **`17,915`** | **`101,468,559`** (`96.77` MiB) | **`[measured]`** |
| 9 | Unwritten glue & remaining leaves (Reader `1.1` remaining `Ready2752` + final assembly, Low `6.2` `JointFourCosts`, Heavy `3.2/3.3` `C5+` 51-cell evaluation + `HeavyInputs` glue, W12 `sign_moment`/`sign_local` glue) | open | — | `+150` to `+450` (central `+280`) | `+1.50` to `+4.50` MB (central `+2.80` MB) | `[estimated]` |
| — | **Pre-Cut Full-Scope Total** | — | — | **`18,065–18,365`** (central **`18,195`**) | **`102.97–105.97` MB** (central **`104.27` MB** / `99.44` MiB) | `[meas.]` + `[est.]` |

---

## 3. Planned Cuts, `astra-w21-minsyntax`, and `ReaderPack` Waterfall

All structural cuts below are **strictly non-overlapping** (zero double-counting between `B6-2`, `B6-5`, `ShrinkExcluded`, and `C1–C8`; `PairedLowProfile17/28` and `ProductScalarStore2752` are already shrunk inside `1e14956398`):

| Step / Cut | Scope & Anchor | File Delta | Byte Delta (Low / Central / High Cut) | Basis |
|---|---|---:|---:|---|
| **`B6-2`** | `Alias29CachedRows` + `142` `Alias29*Eval*` $\to$ `eval%` + `41` check shards (`carbon-3-b6-cached-rows` @ `9d8f6ac8ec`) | `-100` | `-1.97 / -1.97 / -1.97` MB (`-1,968,492` B) | `[measured]` |
| **`B6-5`** | `RimArithmetic` dead-prune (`e66a6a0465`, `-1,835,747` B / `-2f` meas. on union) + acyclic `eval%` on `EndExact78` (`1.92` MB), `FusionEarly34Data` (`1.28` MB), `EndIntervalFresh28` (`0.69` MB) (`BaseTableCompaction2752.md` @ `d4faa00115`) | `-7` | `-4.60 / -4.75 / -4.89` MB | `[meas.]` `-1.84` MB + `[est.]` |
| **`ShrinkExcluded`** | Remaining `astra-w23-shrink` (`315d20a4c3`) swaps not yet in `1e14956398` (`Rank0..3` `-71` KB, `Detailed` `-41` KB, `JointRows22` `-71` KB, `V4..6` `-97` KB, `OneMade` `-77` KB, `ScaleBuilt/Duo` `-114` KB = `-471` KB meas., plus `ScaleAdaptiveCompact*` / `ShrinkTrim`) | `-10` to `-40` (`-25`) | `-0.47 / -0.85 / -1.60` MB | `[meas.]` `-0.47` MB + `[est.]` |
| **`C1`** | `ProductRedesign2752` v3 (`85d0034427`): 33-cell redesign, drop 7 unchosen cells, `eval%` `rawRad`/`valT`, `FullLowDefs` key-tree (target family `13.30` MB / `775f` meas. in union) | `-120` to `-220` (`-170`) | `-5.40 / -6.05 / -6.70` MB | `[estimated]` from `[meas.]` base |
| **`C2` (`LC`)** | Delete `106` `Uniform2754Load*` modules | `-106` | `-0.89 / -0.89 / -0.89` MB (`-887,283` B) | `[measured]` |
| **`C3`** | `Alias29CheckFast2752` v2 (`698acc250c`, target family `880,082` B / `220f` meas. in union) | `-150` to `-190` (`-170`) | `-0.54 / -0.63 / -0.72` MB | `[estimated]` from `[meas.]` base |
| **`C4+` swap** | `neon-3-latefast-c41/c42/c43` (`+335,400` B / `+12f`) minus `fast-swap` deletions (`Prefix0..5`/`Pool1..5`/`FormulaRows` `-89,563` B / `-11f`; `Costs`/`Last*`/`RowsN*`/`Setup..IncompleteSeries` `-3,029,630` B / `-166f`) | `-165` | `-2.78 / -2.78 / -2.78` MB (`-2,783,793` B) | `[measured]` |
| **`C5+`** | `HeavyRetainedFast2752` (`580829477c`, `S1b` already in union; new engine bytes accounted in §2 row 9) | `0` | `0.00` MB (avoids `29.28` MB `(1,29)` cone) | `[measured]` avoidance |
| **`C6`** | `PairedHighFast2752` v2 (`853fbb9636`, target family `802,919` B / `631f` meas. in union) | `-450` to `-550` (`-500`) | `-0.45 / -0.55 / -0.65` MB | `[estimated]` from `[meas.]` base |
| **`C8` swap** | `neon-3-rankcert-fast` (`0dd3d75b97`, `+247,610` B / `+8f` excl. baseline) minus `fast-swap` deletion of `141` `RankCertK*` files in union (`-511,922` B; `145f` / `-518,158` B on `main`) | `-133` | `-0.26 / -0.26 / -0.26` MB (`-264,312` B) | `[measured]` |
| — | **Pre-Minification Residual** | **`16,494–17,174`** (central **`16,812`**) | **`82.51 / 85.54 / 88.61` MB** (`78.69 / 81.58 / 84.51` MiB) | `[meas.]` + `[est.]` |

### Minification (`astra-w21-minsyntax`) and Bundling (`ReaderPack`)

Measured on `astra-w21-minsyntax` (`ee5ab7ecc4`) across the `6,019` union modules retained in its tree:
* **Dense table modules** (`1,182` files): `16,505,703` B $\to$ `15,845,386` B (**`0.960×` `[measured]`**; `0.914×` in `minify-test-1231` `f9d2b4ebb5`).
* **Non-table proof & shared modules** (`4,837` surviving files): `17,818,869` B $\to$ `12,284,670` B (**`0.689×` per-file `[measured]`**; **`0.357×` with `dead3` whole-module pruning `[measured]`** in `f9d2b4ebb5`).

Splitting the `85.54` MB central pre-minification residual into surviving dense tables (`~22.0` MB: residual `FinalPProduct`, `RimArithmetic`, `Heavy S1b`, `LateDirectTables`, `PairedLowProfile`) and non-table proof/shared modules (`~63.5` MB), and applying `astra-w21-minsyntax` (`0.91/0.94/0.96×` on tables; `0.38/0.48/0.62×` on non-table with `dead3`) plus `ReaderPack` (`-1.50` MB central from eliminating `~16,000` duplicated `import` headers, `+0.03` MB for `Mode S2` headers):

| Post-Pack Metric | Low | Central | High | Basis |
|---|---:|---:|---:|---|
| Surviving dense tables after `minsyntax` | `18.8` MB | `20.7` MB | `22.7` MB | `[estimated]` from `[meas.]` `0.91–0.96×` |
| Surviving non-table proofs after `dead3` + `minsyntax` | `23.8` MB | `30.5` MB | `40.3` MB | `[estimated]` from `[meas.]` `0.357–0.689×` |
| `ReaderPack` header dedup (net of `Mode S2` options) | `-1.5` MB | `-1.5` MB | `-1.2` MB | `[estimated]` |
| **Post-Pack Total Bytes** | **`41.1` MB (`39.2` MiB)** | **`49.7` MB (`47.4` MiB)** | **`61.8` MB (`58.9` MiB)** | **`+7.5 / +16.1 / +28.2` MB OVER `33.55` MB** |
| **Post-Pack Filesystem Entries (`Pack41-Safe`)** | **`703`** (`3 + 220 + 480`) | **`820`** (`3 + 277 + 540`) | **`903`** (`3 + 320 + 580`) | `[estimated]` from `ReaderPackS2DryRun` (`596 → 34`) |

---

## 4. Ranked Extra Cuts (Ordered by Bytes Saved per Unit of Work)

Because the central figure (`49.7` MB) is **`+16.1` MB over `32` MiB**, extra cuts are required. Ranked by post-minification bytes saved per unit of engineering effort (all `0.000` $\mu\text{G}$ mathematical shift):

| Rank | Extra Cut | Post-Minify Saving (Low / Central / High) | Effort | Bytes / Work | Notes & Risks |
|---:|---|---:|---|---|---|
| **1** | **`B3b` AST-safe token compression (`PackShrink2752.md`)**: project-namespace flattening (`-2.5` to `-3.8` MB), global declaration alpha-renaming (`-3.2` to `-5.0` MB, preserving `Solution.lean`, `ShrincsGolf.*`, fields, and `syntax`/`macro`/`notation`), delimiter whitespace tightening (`-1.5` to `-2.3` MB), and Base-85 literal string packing (`-1.3` to `-2.4` MB) | **`-10.5 / -13.5 / -16.5` MB** `[est.]` | **M** | **`~13.5` MB / M** | Single tooling pass across entire closure; `0` s kernel replay penalty; `0` math risk. |
| **2** | **`LateDirect` full decoupling (`B2` / `LateDirectDecouple2752`)**: sever remaining edges from `LateDirectChecked` into legacy `LateProduct`/shared cones + hex/Base-85 pack `LateDirectTables` (`994` KB) and `LateDirectFrames` | **`-4.5 / -5.5 / -6.5` MB** `[est.]` | **S–M** | **`~5.5` MB / S–M** | Cuts the `11.22` MB `LateDirectChecked` cone down to `~2.5–3.5` MB raw before minification. |
| **3** | **Deep `FinalPProduct` table compaction (`B6-1`/`B6-3`/`B6-4` beyond baseline `C1`)**: `eval%` `rawRad`/`valT` across all `ProductScalar*Cuts2752*` (`1.64` MB), `FullLowDefs` key-tree (`1.11` MB), `EBankDefs` (`0.66` MB) | **`-2.5 / -3.2 / -4.0` MB** `[est.]` | **M** | **`~3.2` MB / M** | `BaseTableCompaction2752.py` already verified `40/40` cells bit-identical; `0` replay regression. |
| **4** | **`Heavy S1b` table compaction**: pack `Uniform2752RetainedFrontUnivMenu*` + `FrontSelect`/`TransportCheck` (`5.95` MB in `neon-1-heavy-s1b`) via Base-85 / compact `eval%` | **`-2.0 / -2.8 / -3.5` MB** `[est.]` | **M** | **`~2.8` MB / M** | Directly targets the largest new supplier table block outside `int3`. |
| **5** | **`RimArithmetic` remaining tables**: pack `ScaleAdaptiveCompact*` (`1.16` MB) + `ShrinkTrim` (`F2`, `2.71` MB) via Base-85 / shared shelf | **`-1.5 / -2.0 / -2.5` MB** `[est.]` | **M** | **`~2.0` MB / M** | Low risk; pure data encoding. |

**Combined clearance:**
* **Planned cuts + Ranks 1–2 (`B3b` + `LateDirect` decouple):** central **`49.7 - 19.0 = 30.7` MB (`29.3` MiB)** — clears `32` MiB with **`2.7` MiB** margin (high endpoint `~46.8` MB still over).
* **Planned cuts + Ranks 1–4:** central **`~24.7` MB (`23.6` MiB)** — clears `32` MiB with **`8.4` MiB** margin (even high endpoint `~39.3` MB approaches the gate; adding Rank 5 + tighter `dead3` clears the high range too).
