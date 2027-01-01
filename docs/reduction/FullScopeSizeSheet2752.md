# Full-Scope Source Size and File-Count Sheet (2,752 Bytes)

Base revision: `origin/main` at `392d492523`, anchored on `bramcohen/carbon-3-int3-signer` at `1e149563989056e0a122bc10000cb6e5429d3346` and incorporating the true-sink overlay & `ReaderPack41` dry-run measurements from `bramcohen/carbon-3-size-sheet-handoff` (`af9b672201`).
Venue limits (`verifier/verify.py`, `docs/reduction/PackageLimits2752.md`): **`33,554,432` B (`32.000` MiB)** total source bytes, **`8,388,608` B (`8.000` MiB)** max single file, **`1,000` entries** (files + directories; `3` fixed entries `claim.json`, `Solution.lean`, `ShrincsGolfCandidate/`, leaving `997` flat `.lean` files).
Units: `1 MB = 1,000,000 B`, `1 MiB = 1,048,576 B`. Every figure is explicitly marked **`[measured]`** (direct `tools/build.py --source-size`, exact git-tree `header_imports` closure, or `ReaderPack41.py` dry run) or **`[estimated]`**.

---

## 1. Executive Summary

| Metric (after all planned cuts + `astra-w21-minsyntax` + `ReaderPack41` Mode S2) | Low | Central | High | Venue Limit | Central Margin | Status |
|---|---:|---:|---:|---:|---:|---|
| **Packed source bytes** | **46.1 MB** (`44.0` MiB) `[est.]` | **51.2 MB** (`48.8` MiB) `[est.]` | **56.9 MB** (`54.3` MiB) `[est.]` | **33.55 MB** (`32.00` MiB) | **`+17.6 MB` (`+16.8` MiB) OVER** | **FAILS** (needs extra cuts, §4) |
| **Filesystem entries (`--coarse-ext` as-is)** | **~890** `[est.]` | **977** (`1,290` unpruned) `[meas. on 13.1k/15.5k]` | **> 1,000** `[est.]` | **1,000** | **`-23` entries (razor-thin; FAILS without pruning)** | **HAZARD** (fixed by `R2`) |
| **Filesystem entries (with `R2` `--no-instance-split`)** | **~520** `[est.]` | **~580** `[est. from 649→350 meas.]` | **~640** `[est.]` | **1,000** | **`-420` entries under** | **CLEARS** |
| **Max single file** | `< 1.0` MiB `[est.]` | `< 1.5` MiB `[est.]` | `< 2.0` MiB `[est.]` | **8.00 MiB** | **`> 6.0` MiB under** | **CLEARS** |

**Bottom line:**
1. **Bytes do NOT clear `32` MiB** on the planned cuts + current `astra-w21-minsyntax` (`ee5ab7ecc4`) + `ReaderPack41` Mode S2 (`48.8` MiB central, **`+16.8` MiB over**; even if `minsyntax` achieved `-50%` uniformly across all `74.4` MB post-cut raw, `37.65` MB = `35.9` MiB > `32.0` MiB).
2. **File count is a razor-thin hazard** on `ReaderPack41 --coarse-ext` as-is (`1,290` entries unpruned, `977 / 1,000` after `25%` module pruning) because `356` effect providers create `1,293` distinct `(effects, coarse_ext)` strata.
3. **Ranked extra cuts `(R1)–(R4)`** (§4) close **`-16.7` to `-23.8` MB (`-15.9` to `-22.7` MiB)** and **`-350` to `-450` entries**, landing Central at **`~27.5–29.5` MiB (`+2.5` to `+4.5` MiB margin under `32.00` MiB)** and **`~520–640 / 1,000` entries**.

---

## 2. Pre-Cut Full-Scope Supplier Union (`126` True-Sink Roots)

Direct `tools/build.py --source-size` on `bramcohen/carbon-3-int3-signer` (`1e14956398`):
* `SignLogCompleteAssembly2752`: **`11,293` entries (`11,287` files, `6` dirs), `66,889,919` B (`63.791` MiB), largest file `1,917,126` B (`Uniform2754RimArithmeticEndExact78Closed2752`)** `[measured]`.
* (`Uniform2752FinalAssembly2752` alone: `8,966` files, `53,968,289` B `[measured]`; `SignLogOwnerComplete2752` alone: `11,191` files, `66,447,184` B `[measured]`.)

Deduplicated true-sink overlay union over `1e14956398` (overlaying each supplier branch onto `int3-signer` without clobbering `Images2752`/`FinalAssembly`, `LegacyImages2752 → Images2752`, `tools/size_sheet_handoff/build_full_scope_ledger_2752.py` @ `af9b672201`):

| # | Supplier / Obligation | Anchor Branches / Commits | Incremental Modules | Incremental Bytes (B) | Basis |
|---|---|---|---:|---:|---|
| 0 | Base + Signer A5 + Certificate (`SignLogCompleteAssembly2752`) | `bramcohen/carbon-3-int3-signer` (`1e14956398`) | `+11,287` | `+66,889,919` | `[measured]` |
| 1 | Reader `1.1` (all 14 `ReaderInputs` suppliers, deduplicated over `int3-signer`: `astra-w22-nonce` `+606f/+2,399,623` B, `astra-w21-measure` `+52f/+247,576` B, `astra-w17-reader-calls` `+9f/-32,792` B, `astra-w17-reader-gate` `+5f/+39,766` B, `astra-w19-r3o` `+0` B, `neon-2-reader-cheap-inputs` `+2f/+8,484` B, `49` `*Ready2752` branches `+76f/+543,485` B) | `astra-w22-nonce` + `w21-measure` + `w17-calls/gate` + `neon-2` + `49` `*Ready2752` | `+750` | `+3,206,142` | `[measured]` |
| 2 | Heavy `3.1–3.4` (`neon-2-b1a-unsplit-heavy` `-1f/-833` B, `neon-1-heavy-s1b` @ `9705df55e9` `+1,063f/+9,658,455` B incl. `SieveBinsData` pre-`NineBins`, `neon-1-heavy-finaldate` @ `cf3a52a468` all 408 cells `+1,174f/+4,376,821` B) | `neon-2-b1a` + `neon-1-heavy-s1b` + `neon-1-heavy-finaldate` | `+2,236` | `+14,034,443` | `[measured]` |
| 3 | Low `6.1–6.3` (`neon-2-low-rows-terminal` @ `4a495fcaa1` `+1,027f/+3,648,532` B, `astra-w23-m1-joint` + `neon-1-joint-prefix` `+334f/+2,030,916` B, `neon-3-latefast-c41/42/43` + `LateFastEndDP` + `carbon-3-invoice-split` excl. `Baseline`/`Costs`/`End173` `+864f/+6,881,838` B) | `neon-2-low-rows-terminal` + `w23-m1-joint` + `neon-1-joint-prefix` + `neon-3-latefast-*` + `carbon-3-invoice-split` | `+2,225` | `+12,561,286` | `[measured]` |
| 4 | W12 Cert (`w12-cap-reserve` + `rate` + `walk` sink roots; `+249f/+702,460` B if all `SignLogCap*` rooted) | `w12-cap-reserve/rate/walk` | `+20` | `+54,678` | `[measured]` |
| — | **Measured Existing True-Sink Union Subtotal** | — | **`16,518`** | **`96,746,468`** (`92.265` MiB) | **`[measured]`** |
| 5 | Unwritten Lean (16 `Heavy S1b` load slabs `+0.69..1.48` MB, 25 `SourceLowLoad07..31` `+30..48` KB, 11 `Low 6.2` `6.2.2.12-13` mods `+110..240` KB, `Reader` tag-law/bounds glue `+140..380` KB, `W12` `7.7/7.8` leaves `+185..522` KB) | open | `+100 / +118 / +178` | `+1.18 / +1.70 / +2.75` MB | `[estimated]` |
| — | **Pre-Cut Full-Scope Total** | — | **`16,618 / 16,636 / 16,696`** | **`97.93 / 98.45 / 99.50` MB** (`93.39 / 93.89 / 94.89` MiB) | `[meas.]` + `[est.]` |

---

## 3. Non-Overlapping Planned Cuts, `astra-w21-minsyntax`, and `ReaderPack41`

Four overlap traps are explicitly eliminated (always diffing `<tip>~1..<tip>`, never double-counting shared targets):
1. **`B6-2` IS `SwapInventory2752` `S11`**: exclude `CachedRows`/`ShrinkCache` from `ShrinkExcluded` (`2ca184d204`).
2. **`NineBins` (`bc980c847d`, `-4,989,528` B)**: count **once** between `ShrinkExcluded` and `C5+`.
3. **`B6-5d` `eval%` (`d4faa00115`)**: after `2ca184d204`, surviving `Exact78`/`Early34`/`Scale` pool is `39` mods / `1,465,292` B (net `-1.15..-1.36` MB, not `-2.21` MB).
4. **Post-`2ca184d204` `C1e` / `C2` / `C3` pools**: `S06` already shrank `EBank` (leaving `38` mods / `2,914,582` B for `C1e` `Defs+ScalarCells`), `C2` `Uniform2754Load*` is `106` mods / `374,114` B, and `S10` already shrank `Alias29Check*` (leaving `210` mods / `299,086` B for `C3`).

| Step / Cut | Scope & Anchor | Module Delta | Byte Delta (Low / Central / High Cut) | Basis |
|---|---|---:|---:|---|
| **`B6-2`** | `Alias29CachedRows` + `Alias29*Eval*` $\to$ `eval%` + 41 check shards (`carbon-3-b6-cached-rows` @ `9d8f6ac8ec`; `e3b1f2aae4` `-97f / -1,997,791` B) | `-100` | `-1.97 / -1.97 / -1.97` MB (`-1,968,492` B) | `[measured]` |
| **`B6-5a/b/c`** | `RimArithmetic` dead-table & depot prune (`e66a6a0465~1..e66a6a0465`) | `-7` | `-2.68 / -2.68 / -2.68` MB (`-2,675,422` B) | `[measured]` |
| **`B6-5d`** | Acyclic `eval%` on surviving `39` `Exact78`/`Early34`/`Scale` mods (`1,465,292` B, `d4faa00115`) | `0` | `-1.15 / -1.25 / -1.36` MB | `[estimated]` from `[meas.]` pool |
| **`ShrinkExcluded` + `NineBins`** | `2ca184d204` disjoint from `B6-2`/`C8`/`C2`/`Images2752` (`-23f / -3,064,184` B) + `astra-w23-nine` `bc980c847d` (`+1f / -4,989,528` B) | `-22` | `-8.05 / -8.05 / -8.05` MB (`-8,053,712` B) | `[measured]` |
| **`C8` swap** | `neon-3-rankcert-fast` (`0dd3d75b97`) wired via `RankSlicesAll := RankSlicesFast` (drops `145` `RankCertK*` + orphaned `StoreK` helpers) | `-232` | `-1.46 / -1.46 / -1.46` MB (`-1,458,669` B) | `[measured]` |
| **`Part 0` + `C1a..e`** | `ProductRedesign2752` v3 (`85d0034427`): `Part 0` (`-96f / -1.55` MB) + `C1a..e` on surviving `FinalPProduct` (`Defs+ScalarCells` `2.91` MB + `Step*`/`FullLowDefs`) | `-250` to `-330` (`-290`) | `-5.30 / -6.00 / -6.60` MB | `[meas.]` `Part 0` + `[est.]` |
| **`C2` (`LC`)** | Delete `106` `Uniform2754Load*` modules (post-`2ca184d204` size) | `-106` | `-0.37 / -0.37 / -0.37` MB (`-374,114` B) | `[measured]` |
| **`C3`** | `Alias29CheckFast2752` v2 (`698acc250c`, post-`S10` pool `210f / 299,086` B) | `-170` | `-0.18 / -0.22 / -0.25` MB | `[estimated]` from `[meas.]` pool |
| **`C4+` swap** | `103` `LateDirect` shards (`487` KB) $\to$ `FastDP`/`BoxPoly29` (`Costs`/`Last*`/`RowsN*` already excluded in true-sink overlay) | `-88` | `-0.37 / -0.37 / -0.37` MB (`-368` KB) | `[measured]` |
| **`C5+`** | `HeavyRetainedFast2752` (`-17` `Q30` mods; `NineBins` already booked above) | `-17` | `-0.10 / -0.15 / -0.20` MB | `[estimated]` |
| **`C6`** | `PairedHighFast2752` v2 (`853fbb9636`, on `1.57` MB `PairedLow`/`High` pool) | `-50` to `-100` (`-75`) | `-0.85 / -1.12 / -1.40` MB | `[estimated]` from `[meas.]` pool |
| — | **Post-Structural-Cut Raw Residual** | **`~15,500–15,620`** | **`73.2 / 74.4 / 76.3` MB** (`69.8 / 70.9 / 72.8` MiB) | `[meas.]` + `[est.]` |

### `astra-w21-minsyntax` (`ee5ab7ecc4`) and `ReaderPack41` Mode S2 (`e084c8518b`)

* **`astra-w21-minsyntax` (`ee5ab7ecc4`)** measured per family on `SecurityClose + Bands` (`46.24 → 28.11` MB = `-39.21%`, `9,015 → 6,008` mods = `-33.4%`): dense data/table families shrink only **`-1.85%` (`PairedLow`) to `-14.03%` (`Product`)**, while proof/shared families shrink **`-24%` to `-31%`** on surviving bodies (**`-38%` to `-52%`** incl. dead-module drops). It performs **no** identifier alpha-renaming and **no** Base-85 literal packing.
* **`ReaderPack41` Mode S2 (`e084c8518b`)**: **adds `+0.39` to `+0.59` MB net `[measured]`** (`+1.48` MB from per-member `section` + `66 B` `set_option` + `end` wrappers minus `-0.88` MB `import` deduplication).
* **File-count dry run (`ReaderPack41 --coarse-ext`)**: emits **`1,290` entries `[measured]`** on `15,450` unpruned post-cut modules (`> 1,000`!) and **`977 / 1,000` entries `[measured]`** after `25%` `minsyntax` module pruning (`13,130` mods) — razor-thin because `356` effect providers create `1,293` distinct `(frozenset(effects), coarse_ext)` strata.
* **Resulting post-pack bytes (planned cuts + current `minsyntax` + `ReaderPack41` Mode S2)**:
  * **Low**: **`46.1` MB (`44.0` MiB)** (`+12.0` MiB over `32.00` MiB) `[estimated]`
  * **Central**: **`51.2` MB (`48.8` MiB)** (`+16.8` MiB over `32.00` MiB) `[estimated]`
  * **High**: **`56.9` MB (`54.3` MiB)** (`+22.3` MiB over `32.00` MiB) `[estimated]`

---

## 4. Ranked Extra Cuts (Ordered by Bytes Saved per Unit of Work)

All four reserve cuts below are measured directly on the **`15,457` surviving post-cut modules** and have **`0.000` $\mu\text{G}$** mathematical shift:

| Rank | Reserve Cut | Measured Target Pool | Post-Pack Saving (Low / Central / High) | Effort | Bytes / Work | File-Count Impact |
|---:|---|---:|---:|---|---|---|
| **R1** | **`B3b-1 + B3b-2` AST/lexer internal identifier alpha-renaming + non-layout delimiter space stripping** (extend `minsyntax` emitter; preserve `Solution.lean`, `ShrincsGolf.*`, fields, `syntax`/`macro`/`notation`) | `11,878,784` B `≥6`-char identifier excess over 3-char tokens + `3,675,472` B spaces around `, := ( ) [ ] ⟨ ⟩` `[measured]` | **`-9.5 / -11.5 / -13.5` MB** (`-9.1 / -11.0 / -12.9` MiB) `[est.]` | **M** (`~1` script) | **`~11.5` MB / M** | `0` |
| **R2** | **`ReaderPack41` file-top `set_option` hoisting + `--no-instance-split`** (`~20` lines in `ReaderPack41.py`: emit Mode S2 `set_option` once per packed file instead of per-member `section`, and stop splitting strata on ordinary `deriving`/`instance` while keeping `scoped`/`attribute`/`export` + all syntax providers isolated) | `66 B × 12,500` members + `1,293` strata (`7,363` mods: `649 → 350` entries `[measured]`) | **`-0.85 / -0.95 / -1.05` MB** (`-0.81 / -0.91 / -1.00` MiB) `[est.]` | **XS** (`~20` LOC) | **`~0.95` MB + `400` entries / XS** | **`-350` to `-450` entries** (fixes `977/1,000` hazard → `~520–640`) |
| **R3** | **`B3b-3` Base-85 literal packing (`ImageStreamCodec2752`)** on surviving `≥16`-digit hex/int banks outside `C1e`/`B6-5d` (`LateDirectTables` `994` KB, `LateDirectFrames22..28` `~1.12` MB, `LateProductEndData` `272` KB, `ScaleAdaptiveCompact*` `~1.1` MB) | `7,904,892` B hex + `564,009` B decimal literals `[measured]` | **`-2.8 / -3.05 / -3.3` MB** (`-2.7 / -2.9 / -3.1` MiB) `[est.]` | **S–M** | **`~3.0` MB / S–M** | `0` |
| **R4** | **Aggressive `Solution.lean` declaration-tree shake** across `G9.Shared+Chain+Alias29` (`30.36` MB) & `G6.Late+End` (`7.07` MB): prune legacy `Uniform2754ChainLateProof*` modules orphaned once `LateFast` `C4+.2–3` severs `LastAll`/`Costs` + `SignerBypass` (`58` modules / `362` terminal theorems) | `37.43` MB shared/late pools `[measured]` | **`-3.5 / -4.75 / -6.0` MB** (`-3.3 / -4.5 / -5.7` MiB) `[est.]` | **M** | **`~4.75` MB / M** | **`-100` to `-200`** pre-pack modules |

**Combined clearance with `(R1)–(R4)`:**
* Total extra savings: **`-16.7` to `-23.8` MB (`-15.9` to `-22.7` MiB)** (central **`-20.3` MB / `-19.3` MiB**).
* **Final packed bytes**: Central drops from `48.8` MiB $\to$ **`~27.5–29.5` MiB (`+2.5` to `+4.5` MiB spare under `32.00` MiB)**.
* **Final filesystem entries**: **`~520–640 / 1,000`** (`+360` to `+480` entries spare).
