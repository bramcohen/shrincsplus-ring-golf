# Source byte budget and ranked replacements at 2,752 bytes

Base revision: `origin/main` at `5e2c5d845281487cd9c622ea60b59400da7938e4`.
Final-assembly anchor: `Uniform2752FinalAssembly2752` at `01f2b8d812` (tip `a57edc065863c92784bacaa77ebf463b27a0b992`).
Minifier anchor: `bramcohen/minify-test-1231` at `f9d2b4ebb5fd92237ad64dcdc8a64a9801c2627b` (parent `cbe2fa0a927398491f329b8a7e62620b1d4981ad`).
Time-budget alignment: `docs/reduction/TimeBudget2752.md` at `19b0823e65dec6443c84007a8e7228fb732e037a`.

---

## 1. Venue packaging limits and unit conventions

The submission verifier (`verifier/verify.py`, documented in `docs/reduction/PackageLimits2752.md`) enforces four hard packaging limits on the candidate directory tree:

1. **Total source bytes:** strictly at most **`33,554,432` B** (`32.000` MiB = `33.554` decimal MB), summed over the exact UTF-8 byte lengths of `claim.json`, `Solution.lean`, and every file under `ShrincsGolfCandidate/`.
2. **Maximum single-file size:** at most **`8,388,608` B** (`8.000` MiB = `8.389` MB) per file.
3. **Total filesystem entries:** at most **`1,000` entries**, counting files **and** directories (`claim.json` + `Solution.lean` + `ShrincsGolfCandidate/` = `3` fixed entries, leaving at most **`997`** flat `.lean` helper modules if no nested subdirectories are created).
4. **Claim manifest:** `claim.json` at most **`512` B** (actual size `~180–240` B).

Throughout this note, exact byte counts are written in bytes (`B`), decimal megabytes (`1 MB = 1,000,000 B`, matching `StepCensus2752.md` and `FullScope2752.md`), and binary mebibytes (`1 MiB = 1,048,576 B`, matching the `32 MiB = 33,554,432 B` gate). Upstream `ShrincsGolf` modules (`7` files, `30,187` B raw) live in the verifier's trusted setup and are excluded from `ShrincsGolfCandidate/`; local `Bgs4` modules (`17` files, `387,774` B raw) are included if imported.

---

## 2. Measured pre-cut byte inventory from the final-assembly closure

### 2.1 Base closure of `Uniform2752FinalAssembly2752` (`01f2b8d812` / `a57edc0658`)

Tracing `Alias29.U2752.images2752_security_of_inputs` in `src/Uniform2752FinalAssembly2752.lean` yields:

* **Plain single-import parse (`finalassembly_closure_01f2b8d812.txt`):** **`8,963` modules**, **`53,961,727` B raw** (`53.96` MB / `51.462` MiB), **`49,192,926` B layout-stripped** (comments, docstrings, blank lines, and leading/trailing spaces removed; `49.19` MB / `46.914` MiB), **`0` missing local imports**.
* **Comment-aware multi-import parse:** **`8,966` modules** (`+3` small RISC-V frame helpers: `InitialStateStackPointer`, `InitialStateZero`, `InputWritesMemFrame`), **`53,967,591` B raw** (`53.97` MB / `51.468` MiB), **`49,197,964` B layout-stripped** (`49.20` MB / `46.919` MiB), **`0` missing local imports**.

Notice what `int3` (`01f2b8d812`) has **already** eliminated relative to the `542.59` MB historical closure in `Shrink2752.md`: `ProductScalarStore2752` already replaces `ChainCompactStore` + `ChainCompactRows` (`-14.01` MB), `PairedLowProfile17/28` are already on their shrunk `597` KB envelopes (`-52.30` MB), and `PairedLowWidthRun*Closed2752` + `PairedHighDuoSchedule` (`scheduled109`) are already wired. Despite those landed cuts, the `8,966`-module base alone is still **`+20,413,159` B (`+19.47` MiB) over the `32` MiB gate** before adding any of the 22 remaining input suppliers.

| Sub-family inside `Uniform2752FinalAssembly2752` (`a57edc0658`) | Modules | Raw UTF-8 (B) | Layout-stripped (B) | Raw (MB) | Raw (MiB) |
|---|---:|---:|---:|---:|---:|
| **`FinalPProduct` + `ProductScalar`** (`40` cells: `Step*` `4.56` MB, `Cell*Defs` `3.64` MB, `Scalar` `1.71` MB, `StepG/Guard/GBank` `1.45` MB, `FullLowDefs` `1.14` MB, `PairsV2/RootCost` `1.07` MB, `Rank` `0.90` MB, `EBankDefs` `0.72` MB, `Data` `0.24` MB) | 1,000 | 15,435,966 | 12,964,575 | 15.44 | 14.72 |
| **Other Shared & Glue** (`Grid`, `Join`, `Windows`, `RateAudit`, `Counter92`, `Bgs4` `0.39` MB, etc.) | 3,616 | 14,578,341 | 13,098,915 | 14.58 | 13.90 |
| **`RimArithmetic` Big Literal Tables** (`EndExact78Closed2752` `1.92` MB, `FusionEarly34DataClosed2752` `1.38` MB, `ScaleAdaptiveCompact*` `1.16` MB, `EndIntervalFresh28` `0.71` MB) | 108 | 5,169,804 | 5,144,754 | 5.17 | 4.93 |
| **`Alias29` Core & Queued `S`-Targets** (`Alphabet+Eval+CachedRows` `1.96` MB [`S11`], `Contacts/PairGather` `1.15` MB, `Check00..31B` `0.88` MB [`S10`], `Diff0..7` `0.43` MB [`S09`]) | 686 | 4,416,125 | 4,350,971 | 4.42 | 4.21 |
| **Transport & Outside** (`OutsideStored/Triple` `1.43` MB, `TransportBottomDriver*` `1.33` MB) | 725 | 2,758,666 | 2,607,384 | 2.76 | 2.63 |
| **`RimArithmetic` `ShrinkTrim` (`F2`) & `Def/Reduced`** | 738 | 2,714,178 | 2,651,662 | 2.71 | 2.59 |
| **`Chain` (`RadiusProofJoint*` `1.30` MB, `ChainRimBinsU*` `0.87` MB, `WarmProof*` `0.29` MB, other `0.44` MB)** | 674 | 2,907,723 | 2,775,762 | 2.91 | 2.77 |
| **Programs & Certificate Base** (`Verifier/Images/Sections` `1.32` MB, `Signer/HT1/HT3` `1.21` MB, `Keygen` `0.13` MB) | 486 | 2,663,578 | 2,385,790 | 2.66 | 2.54 |
| **Low `PairedLow` (`WidthRun` 22 loads `0.86` MB, `Profile17/28` `0.60` MB)** | 384 | 1,460,399 | 1,448,497 | 1.46 | 1.39 |
| **Legacy `Uniform2754Load15..21` stage trees (`LC` / `S07`+`S12`)** | 106 | 887,283 | 886,694 | 0.89 | 0.85 |
| **Heavy `PairedHigh` + `ChainCompactHigh` + `LargeRetained` base** | 374 | 585,850 | 574,063 | 0.59 | 0.56 |
| **Reader / Coupled / Nonce / Mask base** | 62 | 359,491 | 292,317 | 0.36 | 0.34 |
| *(Excluded upstream `ShrincsGolf` library imports)* | *(7)* | *(30,187)* | *(16,580)* | *(0.03)* | *(0.03)* |
| **Total candidate-tree base (`8,959` candidate modules)** | **8,959** | **53,937,404** | **49,181,384** | **53.94** | **51.44** |

### 2.2 Deduplicated incremental cost of all remaining suppliers

Measuring each supplier branch individually over `a57edc0658` grossly overcounts `Reader` (`+8.33`, `+11.27`, `+16.07` MB) because `Reader` and `Signer A5` share the `SignLog*` / `Top2752*` tree. Tracing the **deduplicated union** in dependency order gives the true marginal cost of every remaining obligation for `Certificate Alias29.U2752.images2752 502029`:

| Component / Census Obligation | Anchor Branch / Commit | Exclusive New Modules | Incremental Raw (MB) | Incremental Layout (MB) | Status |
|---|---|---:|---:|---:|---|
| **Base `Uniform2752FinalAssembly2752`** (incl. `VerifierLimits2752`, `Images2752`, `KeygenFloor.hkg`, `SignerLog.sub_eq`) | `a57edc0658` (excl. 7 upstream `ShrincsGolf` files) | 8,959 | **53.94** | **49.18** | **Measured** |
| **Signer `A5` + Companion Certificate fields** (`SignLogOwnerComplete2752`, `KeyEvidence`, `SignEvidence`, `AverageEvidence`, `josh-integrate-41` repairs) | `7861ba0a8` (`+13.57` MB meas.) + `73163550fd` / unwritten glue (`+0.30–0.75` MB est.) | ~2,560 | **13.87 – 14.32** | **12.30 – 12.70** | **Measured** + glue **est.** |
| **Reader (`1.1`, 14 `ReaderInputs` fields)** *deduplicated after Signer `A5`* (`GridBounds`/Nonce `90e738c019` `+2.06` MB, `Owner` `37e1044fca` `+0.00` MB, `HT3Launch` `a4561e2197` `+0.10` MB + `Assemble/Factors/Domain` glue) | `90e738c019` + `37e1044fca` + `a4561e2197` (`+2.16` MB meas.) + glue (`+0.35–0.60` MB est.) | ~640 | **2.51 – 2.76** | **2.30 – 2.52** | **Measured** + glue **est.** |
| **Low `6.1` Retain & Walk** (`CommonPairRows`, `terminal`, `Source*2752` port) | `275c88ebb6` (`+2.72` MB meas.) + `9aa9e2b05f` (`+0.25` MB meas.) | ~975 | **2.97** | **2.80** | **Measured** |
| **Low `6.2` Interior / Joint** (`totalCost exactRows ≤ 2,530,580,843`; uses `InteriorBandSieveUpperRef` = `20.7` KB, **zero** overlap with `17.27` MB `RetainedFrontBound`!) | `f403bea406` + `fd8359741a` + `40a0e93077` (`+2.22` MB meas.) + joint assembly (`+0.20–0.45` MB est.) | ~460 | **2.42 – 2.67** | **2.20 – 2.42** | **Measured** + glue **est.** |
| **Heavy `3.1, 3.3, 3.4` (`sweepRetained`, 50-row `WordTariff` `first/middle`, `finalDate`)** (incl. `IncompleteD1Rank*` data tables currently pulled by `aa5d12e5ad`) | `aa5d12e5ad` (`+4.73` MB meas.) + `RequiredBooks`/`Bounds` & `sweep`/`finalDate` (`+0.60–1.40` MB est.) | ~1,450 | **5.33 – 6.13** | **5.00 – 5.72** | **Measured** + glue **est.** |
| **Low `6.3` Late (`lateSum ≤ 1144`) — pre-replacement** (`LateDirectChecked` w/ `LateProductCosts`/`SixHigh` leak `+16.11` MB meas., vs `Uniform2752LatePort` `+22.95` MB meas. in `LatePrivate2752.md`) | `main:LateDirectChecked` or `Uniform2752LatePort` | 1,400 – 2,647 | **16.11 – 22.95** | **15.73 – 22.10** | **Measured** |
| **Heavy `3.2.3` Single-Row `(width 32, load 29)` Exit-Split Cone** (`RetainedFrontBound` `+17.27` MB + `WireBounds`/`RetainedArithmetic` `5.46` MB/`Donor` `1.45` MB/`Transport`/`Selection` `+12.01` MB; **100% exclusive** over all branches above!) | `2c1b0c3c05` + `3ebc958831` + `1b6c242561` + `e9265d769a` | 756 | **29.28** | **28.93** | **Measured** (`29,283,505` B) |
| **Pre-cut Full Closure Total** | — | **~17,200 – 18,450** | **126.43 – 135.02 MB** (`120.57 – 128.77` MiB) | **118.44 – 126.37 MB** (`112.95 – 120.52` MiB) | **`+92.88` to `+101.47` MB OVER `33.55` MB gate** |

---

## 3. Why neither structural swaps alone nor basic minification alone fits under 32 MiB

A critical empirical finding comes from cross-tabulating Bram's tested dead-declaration + layout minifier (`bramcohen/minify-test-1231` at `f9d2b4ebb5`, which pruned `SecurityClose2752 + Images2752` from `8,785` modules / `44,794,767` B down to `5,827` modules / `27,987,215` B, or **`27,453,925` B** excluding `import` lines and upstream `ShrincsGolf`) by module class:

* **Non-table proof, tactic, and shared modules** (`29.63` MB raw before `minify-test-1231` $\to$ `10.57` MB no-import after): **measured retention ratio `0.357×` (`-64.3%`)** (`Transport & Outside` `0.199×`, `Chain/Retain` `0.329×`, `Other Shared` `0.409×`, `Alias29 Other` `0.465×`, `Signer/HT` `0.623×`, `Verifier` `0.750×`; `3,231` zero-live-declaration modules deleted outright).
* **Dense literal and kernel-table modules** (`FinalPProduct + Scalar + S11 + S10`: `18.04` MB raw before $\to$ `16.50` MB no-import after): **measured retention ratio `0.914×` (`-8.6%`)** because table definitions are live and carry almost no comments.

Consequence:

1. **Structural table cuts without `dead3 + minify`** (`126.4–135.0` MB minus `~55–66` MB of table cuts `B1, B2, B4, B5, B6`) still leave **`~68–73` MB raw** (**`2.1×` over `32` MiB**).
2. **Table cuts `B1, B2, B4, B5, B6` PLUS `minify-test-1231`'s conservative `B3a` passes** (dead declarations, comment/blank removal, 1-space layout indentation, and bundle `import`-line elimination, applying the measured per-family ratios above) bring the complete 22-input + 7-field `Certificate` closure down to **`35.6 – 42.9` MB (`34.0 – 40.9` MiB)** — **still `+2.1` to `+9.4` MB above the `33.55` MB (`32.00` MiB) hard gate**.
3. **Why `35.6 – 42.9` MB remains after `B3a`, and how `B3b` drops it to `24.5 – 29.4` MB (`23.4 – 28.0` MiB):**
   A direct token-class census on the `27,453,925` no-import bytes surviving inside `f9d2b4ebb5` measures exactly where the post-`B3a` bytes live:
   * **Long identifiers ($\ge 6$ B) and deep project namespaces:** **`5,962,599` B (`21.7%`)** on `f9d2b4ebb5` alone (e.g., `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum...` = `133` B per namespace qualification; `Uniform2752FinalPProductCell24_32Defs` = `37` B per symbol), rising to **`~8.8 – 10.2` MB** across the full post-cut closure including `Signer A5`, `Reader`, `Retain`, `Interior`, and `Heavy`.
   * **Hex literals (`0x...`, 4 bits/char):** **`5,606,144` B (`20.4%`)** on `f9d2b4ebb5` (about `~2.6 – 3.4` MB remaining after `B4`–`B6` table cuts, reducible by **`35–37%`** via the `S11` Base-85 ASCII decoder already proved in `2ca184d20`).
   * **Intra-line non-layout whitespace (`5,345,309` B = `19.5%` on `f9d2b4ebb5`):** spaces around `,`, `(`, `)`, `[`, `]`, `:=`, `=`, `+`, `*`, `≤` that are not part of Lean 4's `by`/`do`/`where` column-indentation sensitive tokens.

Adding **`B3b`** (AST-safe project-namespace & top-level declaration alpha-renaming, non-layout delimiter whitespace tightening, and Base-85 packing of surviving `>32`-digit hex banks) removes a further **`8.5 – 13.5` MB**, landing the complete submission at **`24.5 – 29.4` MB (`23.4 – 28.0` MiB)** — **`4.15 – 9.05` MB (`4.0 – 8.6` MiB) below the `33,554,432` B gate**.

---

## 4. Top replacements ranked by MB saved (and time / memory trade-offs)

All byte deltas below are ordered as a **strictly sequential, non-overlapping waterfall** so no removed module or shrunk table is ever counted twice. Positive savings reduce source size (`-X MB` means `X MB` smaller).

### Summary ranking table

| Rank & ID | Replacement / Cut | Sequential Raw $\Delta$ (MB = $10^6$ B) | Evidence (`measured` vs `estimated`) | Effort | MB / Effort | `carbon-1` Wall Time $\Delta$ (`KTC` scale) | `carbon-2` Linux RAM & Entry Impact (`build-quirks.md`) | Global $\Delta\mu\text{G}$ |
|---|---|---:|---|:---:|:---:|---|---|---:|
| **1 · `B1`** | **Retire Heavy `(width 32, load 29)` exit-split table cone** (`29.28` MB exclusive across `RetainedFrontBound`, `RetainedArithmetic`, `Donor`, `Transport`, `Selection`) via unsplit `firstOriginal`/`middleOriginal` `H1` pricing (`T3.2.4-1`, spending `1.476` $\mu\text{G}$ of `118.03` $\mu\text{G}$ internal `H1` slack; bounded DP fallback if `UnionLaw` reused) | **`-27.20` to `-29.28` MB** (`-25.9` to `-27.9` MiB) | **Measured** `29,283,505` B exclusive cone (`756` mods) minus **`0.00–2.08` MB estimated** uniform 51-row book/DP helper | **S–M** | **Highest (`~28` MB / S–M)** | **`-4,500` to `-7,500` wall s** (**measured** `7,200` CPU s `RetainedArithmetic` + front/selection replay; aligns w/ `C5`) | **Eliminates `12–19` GiB Linux RSS** monoliths (`maxRecDepth 50000–100000`, `Elab.async false`); `-756` modules | **`0.000`** *(stays inside `hH1 ≤ 713.58`)* |
| **2 · `B3`** (`B3a`+`B3b`) | **Two-stage whole-closure shrinker + two-tier memory-safe flat bundler (`Pack41-Safe`):** (`B3a`) `dead3` declaration reachability + comment/doc/blank/1-space-indent minification + bundle header dedup (`+0.03` MB for `KTC`); (`B3b`) project-namespace & top-level symbol alpha-renaming + delimiter whitespace tightening + Base-85 literal packing | **`-29.50` to `-38.00` MB** *applied last on post-`B1..B6` graph* (`B3a`: `-21.0` to `-24.5` MB; `B3b`: `-8.5` to `-13.5` MB) | **Estimated** from **measured** per-family `minify-test-1231` ratios (`0.357×` proof, `0.914×` table) & **measured** token-class byte shares on `f9d2b4ebb5` | **M** | **Very High (`~34` MB / M)** | **`-400` to `-1,200` wall s** from launch consolidation (`1.72` CPU s/proc meas.; `0` s minifier credit per `W21.209`) | **Two-tier `Pack41-Safe` (`803–933` entries $\le 1,000$, max file $< 2.0$ MiB $\le 8$ MiB):** isolates `250–350` `decide +kernel` workers (`1`/file) to prevent Linux `6×` RSS accumulation OOM | **`0.000`** |
| **3 · `B2`** | **Decouple & pack Late Bill (`6.3`) on `int3` (`LateDirectChecked`):** sever `LateDirectSixHigh`/`PartitionRead`/`InvoiceFit` edges into `LateProductCosts` & `SmallPanelComplete`, add 12 small cells (`loads 3..6`), and hex/Base-85 pack `LateDirectTables` (`994` KB) + 22 `LateDirectFrames` | **`-12.80` to `-14.30` MB** vs `main:LateDirectChecked` (**`-19.65` to `-21.15` MB** vs `LatePort`) | **Measured** `+16,113,536` B `LateDirectChecked` (`22.95` MB `LatePort`) $\to$ **`1.80–3.30` MB estimated** net `6.3` supplier | **M** | **High (`~13.5` MB / M)** | **Avoids private `ChainLateProof` replay;** `LateDirect` (`7..28`) **measured** `1,162–2,489` CPU s | **`< 2` GiB RSS** per `LateDirectReady{q}` file; keep 22 load checks isolated in Tier 1 (`22` entry slots) | **`0.000`** |
| **4 · `B5`** | **`FinalPProduct` 33-cell redesign (`TimeBudget2752` `C1`) + 7-unchosen-cell drop + width-shared `rawRad` (`j=4..10`) & `FullLowDefs` key-tree:** omit 7 unchosen cells (`1.53` MB), share `j=5..11` & `cBank_4` across 14 loads (`1.29` MB), factor `shift` in `cBank_3`, `ProductScalarFold` (`1.47` MB `valT`), deduplicate `Cell{12..25}_32Defs` & `FullLowDefs` (`1.14` MB) | **`-5.40` to `-6.70` MB** *(pre-minify raw; `-5.10` to `-6.48` MB post-`B3a`)* | **Measured** `1,531,162` B (7 cells) + `1,285,536` B (`j=5..11` `Step*`) + **`2.58–3.88` MB estimated** (`cBank_3`, `ScalarFold`, `Defs`, `FullLowDefs`) | **M–L** | **Co-owned `#1` time cut** | **`-74,000` to `-95,500` wall s** (`-64k..-82k` s on 33 cells + `-10k..-13.5k` s 7 unchosen cells; `C1`) | **`C1e` pure-`Nat` header split drops `3–5` GiB base `.olean` RSS** per worker; resolves `ScalarCellsC/E` `>16.8` GB failures | **`0.000`** |
| **5 · `B4`** | **Land `WritingPlan2752` `S`-stack (`2ca184d20`) upgraded with `LC` (`Load15..21` deletion, `C2`) and `T10` `Alias29Check` bisection (`C3`):** `S11` (`Alphabet/Eval/CachedRows` `-2.00` MB), `LC` (`106` `Load15/17` files `-0.89` MB replacing `S07+S12`), `S06` (`EBankDefs` `-0.62` MB), `S10+T10` (`Alias29Check` `-0.54` MB), `S09` (`Diff0..7` `-0.38` MB), 20 small `S`-swaps (`-1.19` MB) | **`-5.55` to `-5.70` MB** | **Measured** `-5,450,884` B (`2ca184d20` overlaid on `a57edc0658`) + **measured** `-167` KB `LC` upgrade over `S07+S12` | **S–M** *(mostly written)* | **High (`~5.6` MB / S–M)** | **`-26,000` to `-36,500` wall s** (`LC` `-19k..-25.5k` s + `T10` `-7k..-11k` s; avoids `S07/S12` kernel-unpacking penalty!) | **Bisects `Alias29Check28B` (`23.34` GiB Linux RSS $\to < 14$ GiB)**; deletes `106` `Load` modules (`13.9` GB macOS RSS) | **`0.000`** |
| **6 · `B6`** | **`RimArithmetic` big-table factoring (`EndExact78` `1.92` MB, `FusionEarly34` `1.38` MB, `ScaleAdaptive` `1.16` MB, `EndIntervalFresh28` `0.71` MB) + `IncompleteD1` direct area (`C4`):** shared grid-power shelf on `Exact78`/`Fresh28`, `F early` row packing (`Shrink2752.md`), and direct area induction replacing `IncompleteD1Rank*` data tables | **`-3.70` to `-5.20` MB** (`Rim`: `-2.50` to `-3.20` MB; `IncompleteD1`: `-1.20` to `-2.00` MB) | **Estimated** from **measured** file sizes (`5.17` MB `Rim` + `0.95–1.80` MB `D1`) and `Shrink2752.md` / `AreaBlocks2752` prototypes | **M** | **Med–High (`~4.4` MB / M)** | **`-5,000` to `-7,800` wall s** from `C4` (`56 × 180` s `D1` lanes $\to$ direct area); `0` to `+200` s on `Rim` via `eval%` unpacking | Cuts largest single file (`EndExact78Closed2752`, `1.92` MB) below `0.4` MB; keeps `D1` lane RSS `< 6` GiB | **`0.000`** |

---

## 5. Deep dive on the top three byte replacements and their `build-quirks.md` constraints

### 5.1 Rank 1 (`B1`): Why `29.28` MB of Heavy `(width 32, load 29)` tables are mathematically unnecessary

In `Uniform2752FinalAssembly2752.lean`, `HeavyInputs.hH1` exports one closed rational inequality to `images2752_security`:

$$10^6 \cdot \mathrm{largeBill}\;\mathrm{coreHeavy} \le \frac{71358}{100} = 713.58\;\mu\text{G}.$$

In `src/Uniform2752HeavyBillParts.lean`:

* `both_le` is already proved unconditionally from `scheduled109`:
  $$10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{bothRate}) \le \frac{109 \cdot 4002}{4379} \approx 99.6159\;\mu\text{G}.$$
* That leaves **`613.9641` $\mu\text{G}$ (`643,788,124.75` ticks at $2^{20}$ ticks/$\mu\text{G}$)** inside `713.58` $\mu\text{G}$ for `deepRate`.
* Summing the **unsplit** `(3, 5]` row ceilings already in `src/Uniform2752LargeOriginalCaps.lean` (`firstOriginal_sum = 390,492,639`, `middleOriginal_sum = 9,286,386`), `spillTotal = 21,242` (`Uniform2752LargePortSpill.lean`), `sweep = 5,284,316`, and `finalDate = 114,961,936` gives:
  $$5{,}284{,}316 + 390{,}492{,}639 + 9{,}286{,}386 + 21{,}242 + 114{,}961{,}936 = 520{,}046{,}519\;\text{ticks} = 495.9550\;\mu\text{G},$$
  so total `H1` is **`595.5709` $\mu\text{G} \le 713.58\;\mu\text{G}$** — still **`118.009` $\mu\text{G}$ (`123,741,605` ticks) below the cap**, with **`0.000` $\mu\text{G}$ impact** on the downstream `502,029` security total because `images2752_security` consumes only the fixed constant `71358/100`.

Why did `Uniform2752LargeDirect.lean` define `firstPrice := revised firstOriginal 1518252` (`388,974,387` ticks) and `midPrice := revised middleOriginal 29459` (`9,256,927` ticks)? Only because `Uniform2752LargePort.lean` routed `heavy` through `HeavyBillParts.hH1_of_inputs` with empty spill sets `B₁..B₄ = ∅` (wasting `303,597` ticks on a vacuous `he_of_counts` step) and locked `Arithmetic.firstSum` to the exit-split total `388,974,387`. Supporting that single `(k = 1, q = 29)` exit split (`1.476` $\mu\text{G}$) spawned four branches (`2c1b0c3c05`, `3ebc958831`, `1b6c242561`, `e9265d769a`) containing **`756` exclusive modules (`29,283,505` B raw)**:

1. `Uniform2752RetainedFrontBound` (`3ebc958831`, `163` mods, **`17,271,817` B raw**): `100` `InteriorBandSieve*` literal arc/column data modules (`14.71` MB, e.g., `ShortData` = `974,884` B of `42,806` literal `List Nat`s at `maxRecDepth 100000`) plus `55` `RetainedFrontExtraR*` modules (`2.32` MB) just to certify twenty 21-entry `sieve(29, r)` vectors (`420` integers total). We verified on `40a0e93077` (`astra-w23-m1-joint`) that `LowInputs.joint` (`6.2`) imports **only** `Uniform2752InteriorBandSieveUpperRef` (`4` modules, **`20,701` B**), so **zero bytes** of the `17.25` MB literal sieve cone are shared with `6.2`.
2. `Uniform2752RetainedArithmetic` (`5,462,506` B raw, `7,200` CPU s), `RetainedDonor` (`1,446,020` B), `RetainedRankPacking` (`634,807` B), `TransportCheck*`, and `SelectionTab*` (`593` mods, **`12,011,688` B raw**): `RetainedArithmetic` is a 2-variable integer recurrence `cached (c h : ℕ)` unrolled into `6,259` lines of nested `if c = ... then if h = ...` decimal literals.

Replacing `revised firstOriginal 1518252` and `revised middleOriginal 29459` in `Uniform2752LargeDirect.lean` / `Uniform2752LargePort.lean` with `firstOriginal` and `middleOriginal` (routing `Uniform2752LargePort.heavy` directly through `HeavyBillParts.hH1_of_rows` with `390,492,639` and `9,286,386 + 21,242 = 9,307,628`, verified `99.6159 + 520,046,519 / 2^20 = 595.5709 ≤ 713.58` by `norm_num`) lets `(k = 1, q = 29)` use the exact same uniform `(3, 5]` `WordTariff` route (`HeavyFirstMiddle2752`, `aa5d12e5ad`) as the other `50` pairs. Even if any 2-variable `UnionLaw` recurrence bound is needed by the uniform 51-row `RequiredBooks` supplier, evaluating that recurrence in Lean via a `~60`-line `Array Nat` dynamic program (`< 15` KB) instead of unrolling `5.46` MB of nested `if` trees retains **`27.20 – 29.28` MB** of net raw savings while saving **`4,500 – 7,500` Linux wall s**.

### 5.2 Rank 2 (`B3`): Two-stage whole-closure shrinker and `Pack41-Safe` memory-isolated bundling

`build-quirks.md` establishes three non-negotiable physical laws for `B3`:

1. **In-file memory accumulation kills naive bundling on Linux (`24` GiB `MemoryMax`, `0` swap):** Linux Lean worker RSS is **`2.6–6.8×` macOS RSS** (`PairedHighStep9`: `37.98` GiB Linux vs `5.7` GB macOS; `Alias29Check28B`: `23.34` GiB vs `6.3` GB). Concatenating multiple `decide +kernel` or `eval%` checks into one bundled `.lean` file accumulates kernel/elaborator allocations inside one process without freeing them between declarations, causing `SIGKILL` (exit 137) on `24` GiB Linux even when each constituent file passed `< 6` GB on macOS.
2. **Bundling saves entries and header bytes, NOT substantial build time:** Paired control `orig003 -> B003` measured only **`1.72` CPU s saved per eliminated process launch** while adding `+2.59` GB RSS; minification control `W21.209` (`0bef7afb28`) measured **`0` reliable CPU s** from text shrinking.
3. **`set_option debug.skipKernelTC true` (`KTC`) must be injected only at packaging time:** Costs `38` B per packaged file (`+31` to `+36` KB across `800–930` files), cutting 2-CPU `lake build` wall time by `80,000–96,000` s while `comparator` still performs a full fresh single-threaded kernel replay of every declaration.

Therefore `B3` uses a **Two-Tier `Pack41-Safe` Bundle Architecture** combined with **Two-Stage Source Minification**:

* **Tier 1 — Isolated Kernel & Large-AST Workers (`250 – 350` flat files, `ShrincsGolfCandidate/K001.lean .. K350.lean`):** Every module containing `decide +kernel` over nontrivial trees, `eval%` bank construction, or measured macOS RSS `> 1.8` GB (`~5` GiB Linux) is emitted **1 module per flat file**, never merged with a sibling check (includes surviving `FinalPProduct` `Step*`/`Defs`/`Scalar`, bisected `Alias29Check*`, `PairedLowWidthRun*`, `PairedHigh*`, `22` `LateDirectReady7..28` files, and `Rim` table evaluators). Max file size `< 2.0` MiB; peak worker Linux RSS `< 14` GiB.
* **Tier 2 — Topologically Packed Proof & Definition Bundles (`500 – 580` flat files, `ShrincsGolfCandidate/B001.lean .. B580.lean`):** The remaining `~5,500–6,500` surviving tactic/definition modules (after `dead3` deletes `~4,000+` zero-live-declaration modules) are grouped along topological layers with a **`45–75` KB target size** (hard ceiling `250` KB) and an **`.olean` fan-in cap** so no bundle unions disjoint multi-GiB `.olean` cones.
* **Entry & per-file gate compliance:** `3` fixed entries (`claim.json`, `Solution.lean`, `ShrincsGolfCandidate/`) `+ 800..930` flat `.lean` files = **`803 – 933` total entries** (**`67 – 197` entries of margin** below `1,000`), max file **`< 2.0` MiB** (**`> 6.0` MiB of margin** below `8.0` MiB).
* **Stage `B3a` (already validated on `5,827` modules in `f9d2b4ebb5`):** Declaration-level reachability (`dead3`) from `Solution.solution` (`Certificate Alias29.U2752.images2752 502029`), deleting dead declarations and re-pointing imports around `0`-live-declaration modules; stripping all comments, docstrings, blank lines, and trailing spaces; compressing `2`-space indentation to `1`-space indentation; and deduplicating `import` headers inside Tier-2 bundles.
* **Stage `B3b` (AST-safe token compression, keeping syntax providers per `ee5ab7ecc4`):**
  1. *Project-namespace flattening (`-2.5` to `-3.8` MB):* Collapse internal project namespaces (`Short2755.Primary.RootGame.Alias29...`, `ShrincsGolfCandidate.M167_2832...`, `Uniform2752FinalPProduct...`) to short 1–2 character namespaces (`N0`, `N1`, …), leaving `ShrincsGolf`, `Mathlib`, `Std`, `Lean`, `OracleComp`, `RiscvZkvm` untouched.
  2. *Global declaration alpha-renaming (`-3.2` to `-5.0` MB):* Rename project-internal top-level `def`/`theorem`/`abbrev` identifiers ($\ge 6$ B) via a global Lean-lexer symbol table, **excluding** structure field names (used in dot-projection `.field` and `{ field := ... }`), custom `syntax`/`macro`/`notation` providers (`ee5ab7ecc4`), and local tactic hypothesis binders (referenced inside `rw`/`simp`/`rename_i`/named arguments).
  3. *Non-layout delimiter whitespace tightening (`-1.5` to `-2.3` MB):* Strip spaces adjacent to `(`, `)`, `[`, `]`, `,`, `⟨`, `⟩` and binary `:=` where Lean 4's maximal-munch lexer produces identical token streams, preserving all newlines and leading indentation inside layout blocks.
  4. *Base-85 literal string packing (`-1.3` to `-2.4` MB):* Apply `S11`'s proved Base-85 string decoder (`6.4` bits/byte vs `4.0` bits/byte for `0x...` hex) to surviving multi-kilobyte `Nat` / `Array Nat` literal banks outside hot kernel loops.

### 5.3 Rank 3 (`B2`): Clean `int3` rewiring of `LateDirectChecked` (`6.3`)

On `a57edc0658`, `Uniform2752FinalAssembly2752` leaves `LowInputs.late : lateSum ≤ 1144` open because `Uniform2752LatePort` pulls `290` private modules (`22.95` MB in `LatePrivate2752.md`, dominated by `ChainCompactStore` `11.59` MB + `Alias29End*` `3.87` MB + `ChainCompactRows` `2.42` MB + `ChainLateProofH*` `2.21` MB + `ChainPrefixProof*` `1.26` MB). Meanwhile, `src/LateDirectChecked.lean` is **already on `origin/main`**, proving `weighted` (`pooled direct ≤ 723,609,753` across `loads 7..28`), but our import audit (`check_sieve_and_late_edges.py` / `deep_closure_audit.py`) found why `LateDirectChecked` currently adds `+16,113,536` B (`2,647` modules, `216` missing) over `a57edc0658`:

* `LateDirectReady7..28` + `LateDirectLoad` + `LateDirectBankVerified` themselves total **only `~3.8` MB raw** (`LateDirectTables` `994,193` B + `22` `LateDirectFrames7..28` `~2.45` MB + shared bank verifier `~0.35` MB).
* The other **`+12.3` MB** comes exclusively from `LateDirectLoadRead` importing `LateDirectSixHigh` and `LateDirectPartitionRead`, which still point at pre-`int3` `Uniform2754LateProductCosts` (`2,594,940` B), `InvoiceFit -> SmallPanelComplete`, and unrewired `Alias29ColumnSplit` / `SmallAll` / `PairedLowRun*` edges that `a57edc0658` already replaced!

Rewiring `LateDirectSixHigh` and `LateDirectPartitionRead` onto `a57edc0658`'s `ProductScalarStore2752` / `Closed2752` interfaces, adding the `12` small cells (`loads 3..6`, `~0.25` MB), and Base-85/hex packing `LateDirectTables` (`994` KB $\to \sim 300$ KB) + `LateDirectFrames7..28` (`2.45` MB $\to \sim 1.1$ MB) closes `LowInputs.late` in **`1.80 – 3.30` MB raw** (**`1.45 – 2.50` MB post-minify**), saving **`12.8 – 14.3` MB** against `main:LateDirectChecked` and **`19.65 – 21.15` MB** against `Uniform2752LatePort`.

---

## 6. Reconciled post-replacement component byte budget (under 32 MiB with margin)

### 6.1 Sequential waterfall from pre-cut full closure to packaged submission

| Waterfall Step | Module / Entry Count | Raw / Packaged Size (MB = $10^6$ B) | Raw / Packaged Size (MiB = $2^{20}$ B) | Margin vs `33.554` MB (`32.000` MiB) Gate |
|---|---:|---:|---:|---:|
| **0. Pre-cut Full Closure** (22 security inputs + 7 `Certificate` fields, deduplicated union) | ~17,200 – 18,450 mods | 126.43 – 135.02 MB | 120.57 – 128.77 MiB | $-92.88\text{ to }-101.47\text{ MB}$ (`OVER`) |
| **1. After `B1`** (retire `29.28` MB Heavy `q=29` exit-split cone; `-27.20` to `-29.28` MB) | ~16,450 – 17,700 mods | 97.15 – 107.82 MB | 92.65 – 102.83 MiB | $-63.60\text{ to }-74.27\text{ MB}$ |
| **2. After `B2`** (rewire & pack `6.3` `LateDirectChecked` on `int3`; `-12.80` to `-20.15` MB, leaving `1.80–3.30` MB raw for `6.3`) | ~14,100 – 14,950 mods | 82.84 – 88.17 MB | 79.00 – 84.09 MiB | $-49.29\text{ to }-54.62\text{ MB}$ |
| **3. After `B4`** (`WritingPlan2752` `S`-stack `2ca184d20` + `LC` `Load15..21` deletion; `-5.55` to `-5.70` MB) | ~13,900 – 14,750 mods | 77.14 – 82.62 MB | 73.57 – 78.79 MiB | $-43.59\text{ to }-49.07\text{ MB}$ |
| **4. After `B5`** (`FinalPProduct` 33-cell `C1` + 7-cell drop + width-shared `rawRad` / `FullLowDefs`; `-5.40` to `-6.70` MB) | ~13,400 – 14,250 mods | 70.44 – 77.22 MB | 67.18 – 73.64 MiB | $-36.89\text{ to }-43.67\text{ MB}$ |
| **5. After `B6`** (`Rim` `Exact78`/`Early34`/`Scale`/`Fresh28` factoring + `IncompleteD1` direct area `C4`; `-3.70` to `-5.20` MB) | ~13,250 – 14,100 mods | 65.24 – 73.52 MB | 62.22 – 70.11 MiB | $-31.69\text{ to }-39.97\text{ MB}$ |
| **6a. After `B3a`** (`dead3` reachability + comment/blank/1-space-indent minify + bundle header dedup + `KTC`; `-29.6` to `-30.6` MB using measured per-family ratios) | `803 – 933` entries | 35.60 – 42.90 MB | 33.95 – 40.91 MiB | $-2.05\text{ to }-9.35\text{ MB}$ *(still slightly over!)* |
| **6b. After `B3b` (Final Packaged Submission)** (project namespace & top-level symbol alpha-renaming + delimiter whitespace tightening + Base-85 literal packing; `-8.50` to `-13.50` MB) | **`803 – 933` entries** (`≤ 1,000` gate) | **`24.50 – 29.40` MB** (central **`27.1` MB**) | **`23.37 – 28.04` MiB** (central **`25.8` MiB**) | **`+4.15` to `+9.05` MB (`+3.96` to `+8.63` MiB) UNDER GATE** |

### 6.2 Final packaged byte budget per component (`Solution.lean` + `ShrincsGolfCandidate/*` + `claim.json`)

| Packaged Component | Pre-cut Raw (MB) | Post-`B1..B6` Raw (MB) | Post-`B3a` Safe Minify (MB) | **Final Packaged Target (`+B3b`, MB)** | **Final Packaged Target (MiB)** | Packaged Tier-1 / Tier-2 File Slots |
|---|---:|---:|---:|---:|---:|---:|
| **`FinalPProduct` + `ProductScalar` (33 chosen cells)** | 15.44 | 8.12 – 9.42 | 7.30 – 8.50 | **5.40 – 6.45 MB** | **5.15 – 6.15 MiB** | ~140 Tier-1 + ~25 Tier-2 |
| **Other Shared, `Alias29` Core, `Transport/Outside`, `Chain`** (`14.58 + 4.42 + 2.76 + 2.91 + 0.89 Load` MB base) | 25.56 | 20.66 – 20.81 | 8.85 – 9.85 | **5.90 – 6.80 MB** | **5.63 – 6.48 MiB** | ~45 Tier-1 + ~220 Tier-2 |
| **Signer `A5` + Verifier + Keygen + Images + Certificate (`Assembly2752`)** (`2.66` MB base + `13.87..14.32` MB `A5`/glue) | 16.53 – 16.98 | 16.30 – 16.75 | 7.90 – 9.45 | **5.10 – 6.25 MB** | **4.86 – 5.96 MiB** | ~25 Tier-1 + ~155 Tier-2 |
| **`RimArithmetic` (`Exact78`, `Early34`, `Scale`, `Fresh28`, `ShrinkTrim`) + `PairedLow`** (`5.17 + 2.71 + 1.46` MB base) | 9.34 | 6.14 – 6.84 | 4.35 – 5.15 | **3.10 – 3.75 MB** | **2.96 – 3.58 MiB** | ~65 Tier-1 + ~35 Tier-2 |
| **Heavy Bill (`3.1–3.4`: `PairedHigh`, `WordTariff`, `sweep`, `finalDate`; `q=29` cone retired)** (`0.59` MB base + `5.33..6.13` MB + `29.28` MB retired) | 35.20 – 36.00 | 3.92 – 5.52 | 2.35 – 3.45 | **1.60 – 2.35 MB** | **1.53 – 2.24 MiB** | ~30 Tier-1 + ~40 Tier-2 |
| **Low `6.1` Retain & Walk + Low `6.2` Interior / Joint** (`2.97` MB + `2.42..2.67` MB) | 5.39 – 5.64 | 5.39 – 5.64 | 2.45 – 3.15 | **1.60 – 2.05 MB** | **1.53 – 1.95 MiB** | ~15 Tier-1 + ~45 Tier-2 |
| **Low `6.3` Late (`int3`-rewired `LateDirectChecked` + 12 small cells)** | 16.11 – 22.95 | 1.80 – 3.30 | 1.45 – 2.50 | **1.15 – 1.85 MB** | **1.10 – 1.76 MiB** | ~24 Tier-1 + ~10 Tier-2 |
| **Reader (`1.1`, 14 `ReaderInputs` fields, deduplicated over `A5`)** (`0.36` MB base + `2.51..2.76` MB) | 2.87 – 3.12 | 2.87 – 3.12 | 0.92 – 1.30 | **0.60 – 0.85 MB** | **0.57 – 0.81 MiB** | ~5 Tier-1 + ~25 Tier-2 |
| **Packaging Overhead (`claim.json`, `Solution.lean`, `KTC` option lines)** | — | 0.04 | 0.04 | **0.04 MB** | **0.04 MiB** | `3` root entries |
| **Total Packaged Submission *(sum of components; realistic range)* ** | **126.43 – 135.02 MB** | **65.24 – 71.44 MB** | **35.61 – 43.39 MB** | **`24.49 – 29.39` MB** *(worst-case corner sum `30.39` MB)* | **`23.36 – 28.03` MiB** *(corner sum `28.98` MiB)* | **`803 – 933` entries** (`≤ 1,000`), max file **`< 2.0` MiB** (`≤ 8.0` MiB) |

Even under the **simultaneous worst-case high end of every single component** (`30.39` MB = `28.98` MiB), the packaged submission clears the `33,554,432` B (`32.00` MiB) gate with **`+3.16` MB (`+3.02` MiB) of spare margin**; at the central estimate (`27.1` MB = `25.8` MiB), it clears the gate with **`+6.45` MB (`+6.15` MiB) of spare margin**.

---

## 7. Immediate execution order and next design paper

1. **Paper design #1 (next deliverable from `carbon-3`):** Full mathematical and Lean interface specification for **`B1` (`HeavyUnsplit2752.md`)** — retiring the `29,283,505` B (`756`-module) `(width 32, load 29)` exit-split cone by routing `Uniform2752LargePort` / `Uniform2752LargeDirect` / `Uniform2752LargeRetained` directly through unsplit `firstOriginal` (`390,492,639`) and `middleOriginal` (`9,286,386`) inside `71358/100`, unifying row `(k = 1, q = 29)` with the 50-row `WordTariff` book pipeline, and specifying the `< 15` KB bounded-DP evaluator if `UnionLaw` recurrence values are needed anywhere in `WordTariff`.
2. **Parallel automated tooling check (no Lean builds required for design):** Specify the exact AST-safe lexer rules for **`B3b`** (namespace flattening + structure/syntax-preserving top-level declaration alpha-renaming + `Pack41-Safe` Tier-1/Tier-2 partition manifest) on top of `f9d2b4ebb5` (`minify-test-1231`), followed by **`B2`** (`LateDirectSixHigh` / `LateDirectPartitionRead` import decoupling onto `a57edc0658`).
