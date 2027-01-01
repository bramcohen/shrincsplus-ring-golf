# Retiring and compressing the 29.4 MB Heavy Retained `(1, 29)` cone and supplier costing at 2,752 bytes

Base revision: `origin/main` at `0381d0da68`.
Companion budget note: `docs/reduction/ByteBudget2752.md` on `bramcohen/carbon-3-byte-budget` (`c590ebb3ac0482ea8e04e7b253255d93dd43b127`), item **`B1` (Rank 1)**.
Replay check: `python3 -I -B tools/replay_notes.py HeavyRetainedCompression2752` (`docs/reduction/scripts/HeavyRetainedCompression2752.py`).

---

## 1. Baseline `(1, 29)` cone reconciliation and open-premise audit

### 1.1 Exact supplier import chains and baseline byte totals

In the `8,963`-module `01f2b8d812` (`a57edc0658`) closure (`53,961,727` B raw), `RetainedFrontBound*`, `RetainedArithmetic`, `RetainedDonor`, `RetainedSelection*`, and `IncompleteD1*` are all absent (`0` B) because `Uniform2752FinalAssembly2752.images2752_security_of_inputs` takes `(high : LargePort.HeavyInputs)` (`sweepRetained`, `firstRetained`, `middleRetained`, `finalDate`) as an uninstantiated parameter structure.

The heavy retained table cone enters solely through the four Section-3 (`3.2.3`) supplier branches built for the single cell **`(width u = 32, load q = 29)`** (`k = 1 : Fin 3`, `i = 28`, `q = i + 1 = 29`) of `HeavyInputs.firstRetained` and `HeavyInputs.middleRetained`:

* **Physical wire, arithmetic, and donor (`2c1b0c3c05`, `bramcohen/w11-physical-supplier`):**
  * `Uniform2752RetainedWireBounds → Uniform2752RetainedWirePhysical → Uniform2752RetainedWireHistories → Uniform2752RetainedPhysicalPrices → Uniform2752RetainedAllowance → Uniform2752RetainedTicketCap → Uniform2752RetainedConcrete` (`226,527` B) `→ Uniform2752RetainedRankPacking` (`634,807` B) `→ Uniform2752RetainedArithmetic` (`5,462,506` B).
  * `Uniform2752RetainedWireBounds → Uniform2752RetainedWirePhysical → Uniform2752LargeFirstReadWireConcrete → ... → Uniform2752RetainedSelection → Uniform2752RetainedDonor` (`1,446,020` B).
* **Front sieve (`3ebc958831`, `bramcohen/opus-d1-front-sieve`):**
  * `Uniform2752RetainedFrontBound → Uniform2752RetainedFrontExtraR30..66 → Uniform2752RetainedFrontAgg0..3 → Uniform2752InteriorBandSieveBoundAll → Uniform2752InteriorBandSievePieces0 → Uniform2752InteriorBandSieveColAll → Uniform2752InteriorBandSieveColData0..16` and `SetsData0..35 → ShortData` (`160` generated sieve modules = `17,254,298` B raw).
  * *(By contrast, `LowInputs.joint` `6.2` on `astra-w23-m1-joint` at `40a0e93077` imports only `Uniform2752InteriorBandSieveUpperRef` = `4` modules, `20,701` B raw — zero bytes of the `17.25` MB literal sieve data.)*
* **Transport certificate (`1b6c242561`, `bramcohen/opus-e1-transport`):**
  * `Uniform2752RetainedTransportAll → Uniform2752RetainedTransportRows1..33 → Uniform2752RetainedTransportCheck → Uniform2752InteriorBandTransportCheck` (`44,572` B) & `Uniform2752InteriorBandTransportCheckG` (`250,731` B).
* **Selection certificate (`e9265d769a`, `bramcohen/opus-e1-selection`):**
  * `Uniform2752RetainedSelectionAll → Uniform2752RetainedSelectionRows1..33 → Uniform2752RetainedSelectionTabs → Uniform2752RetainedSelectionTab206..227` (`24` selection files = `2,141,842` B raw).

Measured across git trees:

* **Delta over `01f2b8d812` (`8,963` modules) alone:** **`+1,356` modules, `+30,655,314` B raw (`30.66` MB / `29.24` MiB)** (measured).
* **Strictly exclusive delta over the `14,126`-module core + 50-cell union (`core_50`)** (`01f2b8d812` + `SignLogA5Integration2752` `7fddc4004c` + `SignLogInstalledGrid*` `82a160acda` + `Uniform2752NoncePoolReadout` `90e738c019` + `Uniform2752RetainPort2752` `9aa9e2b05f` + `Uniform2752JointDomination2752` `40a0e93077` + 50-cell `HeavyFirstMiddle2752` `aa5d12e5ad` + 50-cell `Uniform2752LargeFirstRow` / `LargeSweepMatrix` `eaa3694a81`): **`+819` exclusive modules, `+29,438,807` B raw (`29.44` MB / `28.08` MiB)** (measured).

### 1.2 Audit correction on the `29.44` MB baseline: `Recorded.Tables.front` is still open

Direct inspection of `2c1b0c3c05:src/Uniform2752RetainedWireBounds.lean` (lines `16–46`) and `3ebc958831:src/Uniform2752RetainedFrontBound.lean` (matching `AuditHeavyStages2752.md` at `2e1c72d04d`) confirms that `first_bound_of_tables` and `middle_bound_of_tables` take an explicit parameter `(h : Recorded.Tables)` with three fields:

1. **`Tables.transport` (closed at Stage 5):** `Uniform2752RetainedTransportAll.transportSpec_all` (`1b6c242561`) matches `∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) → j < 36 → FirstCover.supported 1 j b → TransportSpec e j b` verbatim.
2. **`Tables.middle` (closed at Stage 5):** `Uniform2752RetainedSelectionAll.selection_all` (`e9265d769a` and `2a54a2d0dd`) matches `∀ e j b, e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29) → j < 36 → FirstCover.supported 1 j b → ∀ s, j < s → s < 36 → Selection e j b s` verbatim.
3. **`Tables.front` (`3.2.3.1` `Tariff.Board.frontCheck e j b`, OPEN even in the `29.44` MB baseline):** `Uniform2752RetainedFrontBound.rowB_eq` (`3ebc958831`) proves `rowB r first z = (rowL r).getD (7 * first + z) 0` for `r ∈ rates20`, but does **not** prove the `612`-case `frontCheck e j b` theorem (`Uniform2752LargeFirstReadWireConcrete.lean:20`), which requires dispatching the `288` closed-form `b = true` cases and `324` `b = false` cases against `(Recorded.price e j b).front i`.

---

## 2. Part `B1-A`: Unsplit `hH1` consumer (`595.570903 ≤ 713.58` $\mu\text{G}$, `0.000` $\mu\text{G}$ top-level change)

### 2.1 Exact rational receipt ledger from `security_2752` down to `large_rows`

1. **Top-level receipt ceiling (`src/Uniform2752Security2752.lean:92,121`):**
   `security_2752` instantiates `witnessed_point2752_36cStoreUAV` at `a = 20,000` and `dd = 1,150` (`a + dd = 21,150 ≤ 21,150`) and exports `hH1 : 10^6 * largeBill coreHeavy ≤ 71358 / 100` (`35,679 / 50 = 713.58` unscaled $\mu\text{G}$), because
   $$\frac{5713}{4002} \cdot \left(\frac{71358}{10^8} + \frac{92}{10^6} + \frac{2}{10^{16}}\right) \le \frac{1150}{10^6}$$
   holds with `0.003756345` unscaled $\mu\text{G}$ spare at `case hh`. Any internal heavy-bill allocation keeping `10^6 * largeBill coreHeavy ≤ 71358 / 100` causes **`0.000` $\mu\text{G}$ change** to `hm`, `hr`, `hcol`, `hh`, `a = 20,000`, `dd = 1,150`, or `hM1`.

2. **Exact unsplit `hH1` evaluation (`UniformHeavy2752.lean` on `astra-w23-uniform-heavy` @ `91d409e0a3`, `2,673` B measured):**
   * **`bothRate` (`HeavyBillParts.both_le`):** $\frac{109 \cdot 4002}{4379} = \frac{15{,}042}{151} \approx 99.615894040\;\mu\text{G}$.
   * **`deepRate` (`Uniform2752LargeCut.large_rows` at `A := keepAll`):** Using the 51 unsplit caps `firstOriginal_sum = 390,492,639` and `middleOriginal_sum = 9,286,386` (`src/Uniform2752LargeOriginalCaps.lean`, `+1,518,252` and `+29,459` ticks over the `(1, 29)` `e = 4` split):
     $$(s_1, s_2, s_3, s_4) = (5{,}284{,}316,\; 390{,}492{,}639,\; 9{,}286{,}386 + 21{,}242,\; 114{,}961{,}936) \implies \sum s_i = \mathbf{520{,}046{,}519\;\text{ticks}},$$
     giving $10^6 \cdot \mathrm{largeBill}(\mathrm{during}\;\mathrm{deepRate}) \le \frac{520{,}046{,}519}{2^{20}} \approx 495.955008507\;\mu\text{G}$.
   * **Combined unsplit `hH1` and exact slack:**
     $$\frac{15{,}042}{151} + \frac{520{,}046{,}519}{1{,}048{,}576} = \frac{94{,}299{,}704{,}561}{158{,}334{,}976} \approx \mathbf{595.570902547\;\mu\text{G}} \le \frac{35{,}679}{50} = 713.58\;\mu\text{G},$$
     leaving **`467,124,190,327 / 3,958,374,400` $\mu\text{G}$ (`118.009097` unscaled $\mu\text{G}$ = `123,741,507.37` ticks)** of unused slack (`123,646,822` ticks below `UniformHeavy2752.heavy_from_totals`'s `643,693,341`-tick ceiling).

| `hH1` Component | Split Baseline (`e = 4` at `(1, 29)`) | **Unsplit `B1-A` (`UniformHeavy2752`)** | $\Delta$ Ticks | $\Delta$ Unscaled $\mu\text{G}$ | Source on `origin/main` |
|---|---:|---:|---:|---:|---|
| `bothRate` (`both_le`) | `15,042 / 151` (`99.615894` $\mu\text{G}$) | **`15,042 / 151` (`99.615894` $\mu\text{G}$)** | `0` | `0.000000` | `Uniform2752HeavyBillParts.lean` |
| `deepRate` 1 · `sweep` (`78` cells) | `5,284,316` (`5.039516` $\mu\text{G}$) | **`5,284,316` (`5.039516` $\mu\text{G}$)** | `0` | `0.000000` | `Uniform2752LargePortTotals.lean` |
| `deepRate` 2 · `early` (`51` cells, `j < 26`) | `388,974,387` (`370.954883` $\mu\text{G}$) | **`390,492,639` (`372.402801` $\mu\text{G}$)** | `+1,518,252` | `+1.447918` | `Uniform2752LargeOriginalCaps.lean` |
| `deepRate` 3a · `middle` (`51` cells, `26 ≤ j < 36`) | `9,256,927` (`8.828094` $\mu\text{G}$) | **`9,286,386` (`8.856188` $\mu\text{G}$)** | `+29,459` | `+0.028094` | `Uniform2752LargeOriginalCaps.lean` |
| `deepRate` 3b · `middleSpill` | `21,242` (`0.020258` $\mu\text{G}$) | **`21,242` (`0.020258` $\mu\text{G}$)** | `0` | `0.000000` | `Uniform2752LargePortSpill.lean` |
| `deepRate` 4 · `finalDate` (`408` cells) | `114,961,936` (`109.636246` $\mu\text{G}$) | **`114,961,936` (`109.636246` $\mu\text{G}$)** | `0` | `0.000000` | `Uniform2752LargeDateCaps.lean` |
| **Total `hH1`** | `594.094890` $\mu\text{G}$ actual | **`94,299,704,561 / 158,334,976` = `595.570903` $\mu\text{G}$** | **`+1,547,711`** | **`+1.476012`** | Spare **`118.009097` $\mu\text{G}$ (`123.74M` ticks)** |

### 2.2 Consumer and `W20` / `W2` plumbing edits for `B1-A`

* **Consumer (`2,673` B already written in `91d409e0a3:src/UniformHeavy2752.lean`):** Wire `UniformHeavy2752.heavy_from_original` into `Uniform2752LargePort.HeavyInputs` (or apply the direct `large_rows keepAll 5284316 390492639 9307628 114961936` proof in `src/Uniform2752LargePort.lean`), change line 1 of `src/Uniform2752LargeOriginalCaps.lean` from `import Uniform2752LargePortExit` to `import Uniform2752LargePort` (verified `0` symbol uses from `LargePortExit`), and set `firstPrice` / `midPrice` in `src/Uniform2752LargeDirect.lean` to `(firstOriginal k q : ℚ)` / `(middleOriginal k q : ℚ)`.
* **Split-flag removal (`-5,500` to `-8,500` B raw across `4` files):** Set `fourth (_ : Fin 3) (_ : ℕ) := false` in `src/Uniform2752LargeFirstTotals.lean` (`eaa3694a81:L28`), `extra (_ : Fin 3) (_ : ℕ) := false` in `src/HeavyMiddleBook2752.lean` (`aa5d12e5ad:L17`) and `src/HeavyFirstDates2752.lean` (`aa5d12e5ad:L24,29,48`), and retire `ExitChange` / `MiddleChange` (`src/Uniform2752LargePortExit.lean` and `src/HeavyMiddleExit2752.lean`). All `51` cells then share the single 8-endpoint set `[1, 2, 3, 5, 8, 13, 20, 33]`.

---

## 3. Supplier Route `S2`: Standalone `(1, 29)` `e = 4` split supplier on `w11 + Astra W23`

Before comparing against the 51-cell unsplit route (`S1`), we measure what **already exists in committed Lean** across the `astra-w23` compression branches for the standalone `(1, 29)` supplier (`9` endpoints `[1, 2, 3, 4, 5, 8, 13, 20, 33]`, `36` dates `j < 36`, `612` supported `(e, j, b)` triples proving both `firstRetained ≤ 46,833,664` and `middleRetained ≤ 1,367,699` at `k = 1, q = 29`).

### 3.1 Exact measured compression on committed `Astra W23` branches (`29,438,807` B $\to$ `2,445,163` B)

Overlaying only the `src/*.lean` files modified relative to `origin/main` on:

* `2c1b0c3c05` (`w11-physical-supplier`),
* `8f0409550a` (`astra-w23-rate-share`, incorporating `d298a023a4` `date-check`, `dd3892580f` `retained-delta`, `5f62127c70` rank bisection, `f08f0f77bc` `eval%` donor, and `554930f51b` `eval%` selection tabs),
* `c1b519f4ad` (`astra-w23-retained-transport`, `ImageStreamCodec2752` transport matrices),
* `2a54a2d0dd` & `41b772b961` (`astra-w20-selection` & `astra-w23-selection`),
* `92cc77e0c6`, `bc980c847d`, & `d94caa134b` (`RetainedFrontWalk` + `NineBins` + `ThreeColumns`),
* `0572f3b2e8` (`astra-w23-front-buckets`: `FrontBuckets`, `FrontMask`, `FrontMenu`, `FrontPrefix`, `FrontReach`, `FrontRoute`, `FrontSlice`, `FrontSplit`, `FrontStream`, `FrontTotal`), and
* `0f0858b95d` (`astra-w23-firstbook`),

yields a **self-contained local import graph (`0` missing project imports, `0` `sorry` / `axiom` / `native_decide`)** whose exclusive footprint over `core_50` drops from **`819` modules (`29,438,807` B) to `772` modules (`2,445,163` B) — a measured reduction of `-26,993,644` B (`-26.99` MB)**:

| `(1, 29)` Component Family | Baseline (`2c1b`+`3ebc`+`1b6c`+`e926`) | **Written `S2 + W23` Overlay (measured)** | Measured $\Delta$ Bytes | Branch / Commit |
|---|---:|---:|---:|---|
| `Uniform2752RetainedArithmetic` (+ `FeeWord`/`LawRebuild`/`RankFlag`/`DonorScale`) | `5,462,506` B (`1` mod) | **`63,885` B** (`51,517` + `12,368` B, `5` mods) | **`-5,398,621` B** | `astra-w23-rate-share` (`8f0409550a`) |
| `Uniform2752RetainedDonor` | `1,446,020` B (`1` mod) | **`2,943` B** (`eval% donors`, `1` mod) | **`-1,443,077` B** | `astra-w23-rate-share` (`8f0409550a`) |
| `Uniform2752RetainedRankPacking` (`box0..box13` bisection) | `634,807` B (`1` mod) | **`170,334` B** (`1` mod) | **`-464,473` B** | `astra-w23-rate-share` (`8f0409550a`) |
| `Uniform2752RetainedConcrete` (`81` 4-date blocks + `ofDelta`) | `226,527` B (`1` mod) | **`42,446` B** (`1` mod) | **`-184,081` B** | `astra-w23-date-check` (`d298a023a4`) |
| `Uniform2752RetainedDated` (signed mixed differences) | `128,974` B (`1` mod) | **`26,069` B** (`1` mod) | **`-102,905` B** | `astra-w23-rate-share` (`8f0409550a`) |
| `Uniform2752RetainedSelection*` (+ `FrontSelect`) | `2,141,842` B (`24` mods) | **`35,560` B** (`26` mods; `31,447` B w/o `FrontSelect`) | **`-2,106,282` B** | `2a54a2d0dd` + `8f0409550a` + `41b772b961` |
| `InteriorBandTransportCheck` + `G` (+ `ImageStreamCodec2752`) | `295,303` B (`2` mods) | **`28,000` B** (`8,976` + `16,827` + `2,197` B, `3` mods) | **`-267,303` B** | `astra-w23-retained-transport` (`c1b519f4ad`) |
| `InteriorBandSieve*` + `RetainedFront*` / `Front*` (`85` mods) | `17,254,298` B (`160` mods) | **`273,878` B** (`Walk` + `NineBins` + `3Col` + `10` `Front*`) | **`-16,980,420` B** | `0572f3b2e8` + `bc980c847d` + `d94caa134b` |
| Remaining exclusive `w11` / `FirstCover` proof modules (`649` mods) | `1,848,530` B (`628` mods) | **`1,802,048` B** (`649` mods, incl. `0f0858b95d` `FirstBook`) | **`-46,482` B** | `2c1b0c3c05` + `0f0858b95d` |
| **Total exclusive `(1, 29)` closure over `core_50`** | **`29,438,807` B (`819` mods)** | **`2,445,163` B (`772` mods, written)** | **`-26,993,644` B** | **Measured across git trees** |

### 3.2 Exact 3-layer decomposition of the `2,445,163` B written `S2 + W23` closure

Partitioning those `772` exclusive modules by dependency on `q = 29` and `k = 1` exposes what is universal vs cell-specific:

| Layer inside `S2 + W23` | Exclusive Mods | Measured Written Bytes | Scope & Reuse across the other `50` cells |
|---|---:|---:|---|
| **`L1a` · Universal `FirstCover` engine** (`RankPacking` `box0..13`, `FrontWalk`/`Bins`/`Agg`/`Minimal`, `FrontBuckets`/`Reach`/`Menu`/`Split`, `TransportCheck*`, `LargeFirst*`, `RetainedContact`) | `692` | **`2,179,890` B** | **Zero** occurrences of `Q29`, `cap29`, `caps29`, or `fourth 1 29`; shared across **all `51` cells** of `FirstCover` (`3.2`). |
| **`L1b` · `Q29`-specialized `LargeFirstRead*` + `SelectionCheck` rules** | `35` | **`97,905` B** | Mentions `Q29` / `cap29`; parameterizing `(q, cap_q, u_q, d_q, K_q)` makes all `727` `L1` modules (**`2,277,795` B**) universal across `q ∈ {29..45}`. |
| **`L2` · Load-`q = 29` tables** (`SelectionTabs`, `11` `SelectionTab206..227` `eval%` files, `RetainedFrontMain`, `FrontTotal`, `FrontSlice`) | `15` | **`18,491` B** | Shared by all **3 widths** `(16, 29)`, `(32, 29)`, `(64, 29)` at load `q = 29`. (`FrontSelect.selection_index` `4,113` B avoids `SelectionTab*` files for `q = 30..45`.) |
| **`L3` · Cell-`(1, 29)` 9-endpoint × 36-date (`612`-triple) slice** (`Arithmetic` `51.5` KB, `Concrete` `42.4` KB, `Dated` `26.1` KB, `Donor` `2.9` KB, `9` `TransportRows*`, `9` `SelectionRows*`, `WireBounds`, `7` wrappers) | `30` | **`148,877` B** | Strictly specific to cell `(k = 1, q = 29)` (`612` triples covering **both** `j < 26` and `26 ≤ j < 36`). |

### 3.3 Remaining unwritten obligations and full closed cost of Route `S2`

To turn `Uniform2752RetainedWireBounds.{first_bound_of_tables, middle_bound_of_tables}` (`2c1b0c3c05`) into closed, hypothesis-free theorems for `(1, 29)`, exactly two small pieces remain unwritten (`FrontStatus2752.md` §"What works and what remains"):

1. **`3.2.3.1` Closing `Recorded.Tables.front` (`Tariff.Board.frontCheck e j b`) on the `0572f3b2e8` `FrontSplit` stack (`52,000 – 103,000` B raw estimated):**
   * **Optimal shared split witnesses (`FrontSplit2752.md`):** `796` `(8-bit mask, 212-bit split)` pairs across the `20 × 21 = 420` `(r, first, z)` sieve entries (`43,780` hex digits = **`44,000 – 56,000` B** raw hex literals, or **`27,500 – 34,000` B** `ImageStreamCodec2752` / Base-85 packed).
   * **20-rate `main_total` + `routed` / `extra_gather` + `split_ok` kernel certificates (`r ∈ rates20`):** `20` small Tier-1 worker files (or `4 × 5` rate batches so depth-14 `FrontBuckets.routed` over `352,211` deletion records stays `< 4.5` GiB RSS per worker) discharging `safe : ∀ i < 30, partialW 0 29 r caps29 i < 2^320` and `split_sieve` (**`18,000 – 35,000` B** raw estimated).
   * **612-case dated dispatch `theorem front_le : ∀ e j b, ... → frontCheck e j b`:** `288` closed-form `b = true` arithmetic checks + `324` `b = false` lookups into `split_sieve` against `(Recorded.price e j b).front i` (**`6,000 – 12,000` B** raw estimated).
2. **Assembling `Recorded.Tables` + integrated VM memory validation (`1,200 – 27,000` B raw estimated):**
   * `def tables_all : Recorded.Tables := ⟨front_le, selection_all, transportSpec_all⟩` (`1,200 – 2,000` B) instantiates `first_bound_of_tables` and `middle_bound_of_tables` unconditionally.
   * Reserve `0 – 25,000` B for splitting `RetainedConcrete` (`81` blocks, `42.4` KB) or `RetainedRankPacking` (`170.3` KB) into `2–6` parallel shards if integrated VM profiling shows `> 4.5` GiB RSS on any single file.

* **Total fully closed Route `S2` cost for `(1, 29)`:** **`2,498,000 – 2,575,000` B (`2.50 – 2.58` MB raw; `~1.15 – 1.45` MB post-`B3a`/`B3b` packaged)** $\implies$ **net `(1, 29)` raw saving `-26.86` to `-26.94` MB** vs the `29.44` MB baseline.
* **Scope boundary:** Route `S2` closes cell `(1, 29)` (`3.2` + `3.3`), leaving the other **`50` cells** `(k, q) ≠ (1, 29)` of `3.2` (`Carbon #5: First retained`) and `3.3` (`W20: FirstSource.middle`) to be closed separately.

---

## 4. Supplier Route `S1`: Uniform 8-endpoint `51`-cell architectures (`B1-A` / `UniformHeavy2752`)

### 4.1 Avoiding the `L1` double-count when pricing Route `S1`

A critical structural finding from inspecting `w2-firstrow-r2` (`eaa3694a81:src/Uniform2752LargeFirstRow.lean`) alongside `astra-w20-heavy` (`aa5d12e5ad:src/HeavyFirstMiddle2752.lean`) and `ReadyList2752.md` (`3700421609`, Carbon #5 `3.2 · First retained`):

* `W20` (`aa5d12e5ad`) provides a non-`FirstCover` 51-cell path **only** for `3.3` (`middleRetained`, `j ∈ Ico 26 36`, via `FirstSource.middle` conditional on `RequiredBooks` and `Bounds`) and `3.4` (`finalDate`, `j ∈ Ico 36 44`).
* For **`3.2` (`firstRetained`, `j ∈ range 26`)**, `w2-firstrow-r2` (`eaa3694a81`) proves `FirstCover.first_row` **conditional on `FirstCover.Quoted k q (range 26) R cap` and `budget`** for all `51` cells `(k ∈ Fin 3, q ∈ {29..45})` — the **exact same `FirstCover.Quoted` interface** proved at `(1, 29)` by `w11 + W23`!
* Consequently, **Layer `L1` (`727` modules = `2,277,795` B = `2.28` MB)** is **not** retired when `(1, 29)` switches from `S2` to `S1`; `L1a` (`2.18` MB) + `q`-parameterized `L1b` (`0.10` MB) is **retained and reused across all `51` cells of `3.2`**. Booking `-29.3` MB for `S1` by deleting `L1` without charging a separate 51-cell `3.2` producer would double-count `2.28` MB.

### 4.2 Architecture `S1a`: Uniform 8-endpoint `FirstCover` for `3.2` (`j < 26`) + `W20` `FirstSource.middle` for `3.3` (`26 ≤ j < 36`)

1. **True marginal byte delta at `(1, 29)` (`S1a` vs `S2 + W23`):**
   * Under `B1-A` (`UniformHeavy2752`), cell `(1, 29)` drops endpoint `e = 4` (`9 → 8` endpoints) and hands dates `26..35` to `W20` `FirstSource.middle`, shrinking `(1, 29)`'s `L3` certificate count from **`612` triples (`9 × 68`) to `384` triples (`8 × 48`, `-37.3%`)** (`L3` slice drops from `156–163` KB to **`93,000 – 110,000` B est.**) and retiring `Uniform2752LargePortExit`, `HeavyMiddleExit2752`, and `fourth` / `extra` (`-5,500` to `-8,500` B).
   * **True incremental `(1, 29)` saving of `S1a` beyond `S2 + W23`:** **`-50,000` to `-76,000` B (`-0.05` to `-0.08` MB estimated)**, plus uniform 8-endpoint indexing across all `51` cells.
2. **Full 51-cell cost to close `3.2` + `3.3` under `S1a` (above `core_50`):**
   * **Shared `3.2` engine (`L1a` + `q`-parameterized `L1b`):** **`2.29 – 2.33` MB** (`2,277,795` B measured + `10–50` KB `q`-parameterization).
   * **All `17` loads `q ∈ {29..45}` of `L2` (`sieve(q, r)` `FrontTotal` + `FrontSplit` cuts; `FrontSelect.selection_index` eliminates per-load `SelectionTab*` files for `q = 30..45`):** **`0.55 – 0.95` MB raw estimated**.
   * **All `51` cells of 8-endpoint `j < 26` (`376`/`384`/`392` triples/cell) `L3` slices:** **`1.65 – 2.45` MB raw estimated** if grouped by load `q ∈ {29..45}` (`17` load modules sharing front schedules across the `3` widths `16, 32, 64`), or `2.80 – 4.20` MB if emitted as `51 × 3` separate per-cell files.
   * **`W20` `3.3` completion (`HeavyFirstMiddle2752`):** `1,928,814` B (`720` exclusive modules) already inside `core_50`, **plus `0.15 – 0.35` MB raw estimated** of unwritten Stage-3/4 Lean for `3.3.2` `RequiredBooks` (`Provider` / `Offer` / `Rates` / `Picks`, `118,423` B paper allowance in `PaperBalance2752.md`) and `3.3.5` `Bounds`.

### 4.3 Architecture `S1b` (Strategic Option): Uniform 8-endpoint `FirstCover` for **both** `3.2` and `3.3` (`j < 36`), retiring `HeavyFirstMiddle2752` (`-1.93` MB measured)

Inspection of `eaa3694a81:src/Uniform2752LargeFirstRow.lean` (lines `88–95`) shows `FirstCover.middle_row` **already** proves `middleRetained` (`Ico 26 36`) for arbitrary `(k, q)` (`29 ≤ q ≤ 45`) from `FirstCover.Quoted k q (Ico 26 36) R cap` — the exact mechanism `w11` uses at `(1, 29)`!

* Extending the 17 load-grouped 8-endpoint `L3` slices from `j < 26` (`376–392` triples/cell) to `j < 36` (`536–552` triples/cell, `+41.7%` rows in `Dated` / `RateShare` / `Concrete`) adds **`+0.55` to `+0.95` MB raw estimated** across all `51` cells.
* In exchange, `FirstCover.first_row` + `FirstCover.middle_row` discharges **both `HeavyInputs.firstRetained` (`3.2`) and `HeavyInputs.middleRetained` (`3.3`) across all `51` cells** with **zero dependency on `W20`'s unwritten `3.3.2` `RequiredBooks`**, allowing `HeavyFirstMiddle2752`'s **`720` exclusive `3.3` modules (`1,928,814` B = `1.93` MB measured over `01f2b8d812 + LargeFirstRow + 3.4 shared`)** to be disconnected and avoiding `0.15 – 0.35` MB of unwritten `3.3.2` Lean:
  $$\Delta_{\mathrm{S1b - S1a}} = -1.93\;\text{MB (measured `HeavyFirstMiddle2752`)} - (0.15\text{--}0.35)\;\text{MB (unwritten `3.3.2`)} + (0.55\text{--}0.95)\;\text{MB (`j ∈ [26,36)` `L3` rows)} = \mathbf{-1.13\;\text{to}\;-1.73\;\text{MB net}}.$$

---

## 5. Master `(1, 29)` and `51`-cell `B1` supplier costing ledger

| Supplier Architecture | Exclusive `(1, 29)` Raw Bytes (over `core_50`) | Net `(1, 29)` Saving vs `29.44` MB Baseline | Total Added Raw Bytes to Close **All `51` Cells** of `3.2 + 3.3` (incl. `core_50`'s `1.93` MB `HeavyFirstMiddle` where kept) | Open Proof Premises Remaining | Linux Wall / Peak Worker RSS |
|---|---:|---:|---:|---|---|
| **Baseline `(1, 29)` cone** (`2c1b0c3c05` + `3ebc958831` + `1b6c242561` + `e9265d769a`) | **`29,438,807` B** (`819` mods, measured) | `0` B | N/A (`1` cell only; `50` cells still open) | `Tables.front` (`3.2.3.1` `frontCheck`) open at `(1, 29)`; `50` cells of `3.2 + 3.3` open | `~5,500–8,800` wall s on `(1, 29)`; `12–19` GiB est. RSS |
| **Route `S2`: Standalone `(1, 29)` `e = 4` split on `w11 + Astra W23`** (`8f0409550a` + `c1b519f4ad` + `0572f3b2e8` + `d94caa134b`) | **`2.50 – 2.58` MB** (`2,445,163` B measured written + `53–130` KB est. `Tables.front` & glue) | **`-26.86` to `-26.94` MB** (`-26.99` MB measured on written files) | `(1, 29)` closed (`2.50–2.58` MB); **`50` other cells** add `+2.05` to `+3.30` MB est. (`3.2` `L2+L3`) + `1.93` MB `HeavyFirstMiddle` + `0.15–0.35` MB (`3.3.2`) = **`6.63 – 8.16` MB** total | Only `3.2.3.1` `Tables.front` (`796` splits + `20` rates + `612`-case `front_le`) + `Tables` glue for `(1, 29)` | **`350 – 850` wall s** for `(1, 29)`; **`< 4.5` GiB** (`20` rate shards) |
| **Route `S1a`: Unsplit `B1-A` (`UniformHeavy2752`) + 51-cell `FirstCover` (`3.2`) + `W20` `FirstSource.middle` (`3.3`)** | **`2.38 – 2.50` MB** (`L1` `2.28` MB shared with `50` cells; marginal `(1, 29)` slice **`0.09 – 0.11` MB**) | **`-26.94` to `-27.06` MB** (`-50` to `-76` KB true marginal delta vs `S2`) | `4.50 – 5.75` MB est. (`51`-cell `3.2` load-grouped) + `1.93` MB measured `HeavyFirstMiddle` + `0.15 – 0.35` MB est. (`3.3.2`) = **`6.58 – 8.03` MB** total | `q`-param `L1b` (`35` mods), `17`-load `FrontSplit`, `51`-cell `j < 26` `L3` tables, `W20` `3.3.2` `Offer`/`Rates` | **`1,800 – 3,800` wall s** across all `51` cells; **`< 4.5` GiB** |
| **Route `S1b`: Unsplit `B1-A` (`UniformHeavy2752`) + 51-cell `FirstCover` for BOTH `3.2 + 3.3` (`j < 36`), retiring `HeavyFirstMiddle2752`** | **`2.42 – 2.53` MB** (`L1` `2.28` MB shared; marginal `(1, 29)` slice **`0.13 – 0.15` MB**) | **`-26.91` to `-27.02` MB** on `(1, 29)` **plus `-1.93` MB measured `HeavyFirstMiddle2752` retired!** | `2.29–2.33` MB (`L1`) + `0.55–0.95` MB (`17`-load `L2`) + `2.20–3.40` MB (`51`-cell `j < 36` `L3`) = **`5.04 – 6.68` MB** total (`0` B `HeavyFirstMiddle`!) | `q`-param `L1b` (`35` mods), `17`-load `FrontSplit`, `51`-cell `j < 36` `L3` tables (**`3.3.2` `RequiredBooks` eliminated!**) | **`2,200 – 4,400` wall s** across all `51` cells; **`< 4.5` GiB** |

### Recommended execution sequence (no Lean written until `primary` approves)

1. **Close `(1, 29)` end-to-end on `S2 + W23` (`53–130` KB of new Lean) and run one integrated VM gate:** Wire the `796` optimal 220-bit splits (`FrontSplit2752.md`), the `20`-rate `main_total` + `routed` checks (`0572f3b2e8`), and the `612`-case `front_le : frontCheck e j b` + `def tables_all : Recorded.Tables` onto the `8f0409550a` + `c1b519f4ad` + `d94caa134b` stack, then queue an integrated VM build + `lean4export` + `comparator` run on `Uniform2752RetainedWireBounds`. This locks in **`-26.86` to `-26.94` MB** on `(1, 29)` and empirically validates `eval%` / `routed` memory and kernel time on `1` cell before scaling to `51` cells.
2. **Adopt `B1-A` (`UniformHeavy2752.heavy_from_original`, `2,673` B at `91d409e0a3`) and choose `S1b` vs `S1a` for the remaining `50` cells:** Parameterize the `35` `L1b` modules (`97.9` KB) over `(q, cap_q, u_q, d_q, K_q)`. If `W20`'s `3.3.2` `RequiredBooks` is not yet written in Lean, running the load-grouped 8-endpoint `FirstCover` tables through `j < 36` (**`S1b`**) closes **both `3.2` and `3.3` for all `51` cells** while disconnecting **`1,928,814` B (`720` modules) of `HeavyFirstMiddle2752`**.
