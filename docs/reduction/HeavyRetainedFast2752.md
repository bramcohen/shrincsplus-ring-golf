# `HeavyRetainedFast2752`: Fast Kernel Supplier Design for All Four `HeavyInputs` (`C5 + C5+`, Building on Route `S1b` and `B1-A`)

Base revision: `origin/main` at `9a38d48909dbdc541d6ea124a7cae6cdebba8eae`.
Companion notes:
- `docs/reduction/TimeBudget2752.md` (`bramcohen/carbon-1-time-budget-v3` @ `971b4507e978da417736e19164edcd0e6f25cb4f`), cut **`C5`** and incremental extension **`C5+`**.
- `docs/reduction/HeavyRetainedCompression2752.md` (`bramcohen/carbon-3-heavy-retained` @ `c1373dcd80`), **Route `S1b`** + **`B1-A`** (`bramcohen/neon-2-b1a-unsplit-heavy` @ `f137edc32d`), generalizing entry 49 (`bramcohen/carbon-3-retained-front-612` @ `ce2cc4ef98`) to all `51` cells and `neon-1`'s `Sweep{16,32,64}Ready2752` (`26d0541b08`, `862dae3998`, `1f150fe527`).
- `docs/reduction/PackingPlan2752.md` (`bramcohen/carbon-2-packing-plan` @ `89b510ded1`).

Replay check: `python3 -I -B tools/replay_notes.py HeavyRetainedFast2752` (`docs/reduction/scripts/HeavyRetainedFast2752.py`).

---

## 1. Scope, Closure Boundary, and Why Naive `51`-Cell Scaling Blows Checked Time and File Count

### 1.1 Supplier-side placement (`+72 MB` 22-input supplier side, zero double-counting with the `53.55 MB` base closure)

In `src/Uniform2752FinalAssembly2752.lean` (`8b0dacbaa7`, `8,943` reachable modules = `53,549,660 B` measured), `images2752_security_of_inputs` takes `(high : LargePort.HeavyInputs)` as an uninstantiated parameter record with four fields:

1. **`sweepRetained` (`3.1`)**: `78` high-load cells (`k : Fin 3`, `46 ≤ q < edgeCut k` = `23 + 27 + 28` rows, `5,284,316` ticks measured).
2. **`firstRetained` (`3.2`)**: `51` low-heavy cells (`k : Fin 3`, `q ∈ 29..45`, dates `j ∈ range 26`, `390,492,639` ticks measured under `B1-A`).
3. **`middleRetained` (`3.3`)**: `51` low-heavy cells (`k : Fin 3`, `q ∈ 29..45`, dates `j ∈ Ico 26 36`, `9,286,386` ticks + `21,242` middle-spill ticks measured under `B1-A`).
4. **`finalDate` (`3.4`)**: `408` late-date cells (`k : Fin 3`, `q ∈ 29..45`, `j ∈ Ico 36 44`, `114,961,936` ticks measured).

Because `HeavyInputs` is a parameter of `Uniform2752FinalAssembly2752`, **100% of the heavy retained table cone sits on the `+72 MB` 22-input supplier side** (`0 B` of `RetainedFront*`, `RetainedArithmetic*`, `RetainedSelection*`, `HeavyFirstMiddle2752`, or `HeavyEarlyFinal2752` is inside the `53.55 MB` `8b0dacbaa7` base closure; note that `origin/main` currently carries `115` `src/Uniform2752InteriorBandSieve*.lean` files = **`14,927,750 B` measured**, of which `ColData*` `4,246,064 B`, `SetsData*` `2,808,004 B`, `ShortData` `974,884 B`, and `Pieces*` `233,608 B` = **`8,262,560 B` across `32` files measured** are dead under the `FrontBuckets` route, and `BinsData0..33` `5,006,058 B` across `34` files measured compresses to `92,506 B` on `NineBins`).

### 1.2 Foundation: `B1-A` + Route `S1b` across all `51` cells

- **`B1-A` (`bramcohen/neon-2-b1a-unsplit-heavy` @ `f137edc32d`)**: Sets `firstPrice := firstOriginal` (`390,492,639` ticks vs `388,974,387` split, `+1,518,252` ticks) and `midPrice := middleOriginal` (`9,286,386` ticks vs `9,256,927` split, `+29,459` ticks) in `src/Uniform2752LargeDirect.lean`, and sets `FirstCover.fourth _ _ := false`. Total heavy bill shifts by `+1,547,711` ticks = **`+1.476012 μG` measured** to `hH1 = 94,299,704,561 / 158,334,976 ≈ 595.570903 μG ≤ 713.58 μG`, leaving **`118.009097 μG` spare measured** while unifying all `51` cells onto the **8-endpoint set `[1, 2, 3, 5, 8, 13, 20, 33]`** (retiring endpoint `e = 4`).
- **Route `S1b` (`HeavyRetainedCompression2752.md` §4.3, `neon-1` `S1b` route)**: Extends `FirstCover.first_row` (`j ∈ range 26`) + `FirstCover.middle_row` (`j ∈ Ico 26 36`, already proved in `eaa3694a81:src/Uniform2752LargeFirstRow.lean`) across all `51` unsplit 8-endpoint cells (`j < 36`), discharging **both `3.2` (`firstRetained`) and `3.3` (`middleRetained`) from one unified `FirstCover` supplier**, disconnecting `HeavyFirstMiddle2752` (**`-720` exclusive modules, `-1,928,814 B` measured** over `core_50`), and eliminating unwritten `3.3.2` `RequiredBooks`.

### 1.3 Four Checked-Time & File-Count Bottlenecks When Scaling Entry 49 (`ce2cc4ef98`) to All `51` Cells

Full enumeration of all `51` unsplit `B1-A` `S1b` cells (`u ∈ {16, 32, 64}`, `q ∈ 29..45`, `e ∈ [1, 2, 3, 5, 8, 13, 20, 33]`, `j ∈ 0..35`) by `HeavyRetainedFast2752.py` establishes exact workload totals:

- **Supported `(k, q, e, j, b)` triples across `51` cells (`j < 36`)**: **`27,744` triples measured** (`14,688` `b = false` + `13,056` `b = true`; `536`, `544`, and `552` triples/cell at `u = 16, 32, 64`).
- **`b = false` `sieve(q, r)` evaluations**: **`1,010` `(k, q, r)` rate calls measured** if evaluated cell-by-cell (`51` cells), vs **`457` distinct `(q, r)` rate calls measured** when grouped by load `q ∈ 29..45` (`20` at `q = 29, 30`; `25` at `q = 31`; `28` at each `q ∈ 32..45`).

Scaling the `(1, 29)` entry-49 (`ce2cc4ef98`) + `Astra W23` (`8f0409550a`) templates naively to `51` cells (or even `17` loads) hits four severe checked-time and packaging bottlenecks:

1. **Bottleneck 1 — `53,760`-bit packed `Nat` walk (`partialW 320`) + duplicate `safeRate` walk (`partialW 0`)**:
   In `ce2cc4ef98:src/Uniform2752RetainedFrontRates0..4.lean`, each rate `r` executes **two separate kernel declarations**: `safeRate r` (`partialW 0 q r caps i < 2^320` for `i ≤ min(q, 33)`) and `checkMainSlots (finalWord r)` (`partialW 320 q r caps i`, which shifts and adds **`168 × 320 = 53,760`-bit (`840`-limb!) packed integers** on every `(M, η, low)` row of `binsD i`). At `(1, 29)` (`RetainedFrontSieve2752.md:112`), a single rate `r = 30` packed walk was measured at `76 s` kernel CPU and `2.9 GB` RSS. Across `457` `(q, r)` pairs (`15,320` `(q, r, i)` walks measured; `33,662` walks if per-cell), naive `partialW 320` + separate `safeRate` would burn **`8,000–18,000+ CPU s` (Estimated, unmeasured in Lean)**.
2. **Bottleneck 2 — Per-load `352,211`-record `routedMenu` scatter (`17 × 5 = 85` `eval%` + `decide +kernel` shards)**:
   In `ce2cc4ef98:src/Uniform2752RetainedFrontMenuBridge.lean`, `routedMenu caps29 m 14 ((stream col).map (tag keyCode))` bakes `caps29` into `leafMenu`, scattering **`352,211` `(BinKey × Profile)` deletion records** across `5` `maxHeartbeats 0` `eval%` + `decide +kernel` shard files. Repeating `computeMenuShard` across `17` loads `q ∈ 29..45` would scatter **`17 × 352,211 = 5,987,587` records** across `85` `eval%` shard files.
3. **Bottleneck 3 — Per-cell `L3` file and `decide +kernel` explosion (`51 × 30 ≈ 1,530` files, `~5,859` declarations)**:
   At `(1, 29)`, `L3` uses `30` modules (`RetainedArithmetic`, `RetainedConcrete` with `9 × 9 = 81` `decide +kernel` subgoals, `RetainedDated`, `RetainedDonor`, `9` `TransportRows*`, `9` `SelectionRows*`, plus `11` `SelectionTab*` `eval%` files). Cloning `30` files across `51` cells (`1,530` files) breaches the **`1,000`-file contest limit** before `ReaderPack41` and flushes Lean's `type_checker` `m_whnf_cache` thousands of times across shared `TransportCheck` (`JN`, `WN0..8`), `Rank.Packed` (`leaves0..7`), and `FrontSelect` tables.
4. **Bottleneck 4 — `3.4 finalDate` `408`-declaration cache flush & `ℚ.normalize` `gcd` overhead (`+ 3.1` rational `gcd`)**:
   In `8074f86ebd:src/HeavyEarlySeed2752.lean`, `ClosePool.Early.result k n cut j` was specifically factored through `seed` (step `24`, shared across `j ∈ 36..43`), `layer28` (step `28`, shared across `{36, 37}` and `{38..43}`), and `sharedPair` (shared across `{2m, 2m+1}`). Evaluating `final_of_paired`'s `408` inequalities in separate `decide +kernel` declarations wipes `m_whnf_cache` between dates, running **`16,524` `ClosePool.Early.resume` steps instead of `6,120` measured (`2.700×` redundant prefix-pool work)**, recomputing `shortRate L p q d` **`408` times instead of `136` measured (`3.000×`)**, and executing `ℚ.normalize` (`Nat.gcd`) across `408 × 9 = 3,672` rational ceiling summands (plus `78` rational `gcd` reductions in `3.1` `Sweep{16,32,64}Ready2752`).

---

## 2. Three-Part Fast Kernel Redesign (`C5+.1`, `C5+.2`, `C5+.3`)

### 2.1 `C5+.1` — `168`-Slot `Array Nat` Main Walk (`partialArr`) + `q`-Independent `UniversalRawMenus` (`3.2 + 3.3` Front Sieve)

#### `C5+.1a`: Single-pass `168`-slot `Array Nat` walk replacing `partialW 320` + `safeRate`

Instead of packing `168` fields into a `53,760`-bit `Nat` (`packA 320 * encW 320`) and running a second `partialW 0` pass (`safeRate`) to rule out inter-lane carry overflow:

1. **Direct `Array Nat` accumulation (`partialArr q r caps i : Array Nat`, size `168`)**:
   Initialize `acc := Array.mkArray 168 0`. For each `(M, e)` (`M < 34`, `e < 3`) with non-empty `P := profilesFor q r caps M e`, walk `keyRows (binsD i) M e` once in decreasing `low` order, maintaining the `≤ 8`-entry running `best : Array Nat` (`vmax`), and update `acc.modify (21 * j_off + col) (· + best[j_off] * cnt)` for each `(col, cnt) ∈ row.2`.
2. **One bridge theorem `partialArr_eq` (`O(168)` structural induction on `keyRows`, proved once in `Uniform2752RetainedFrontWalkFast.lean`)**:
   Proves `(partialArr q r caps i).getD (21 * j + col) 0 = partialRef q r caps i j col` directly from `bins_of_good`, with **zero bit-width side condition (`safeRate` is eliminated entirely: `0` `partialW 0` walks!)**.
3. **Exact measured bit-width across all `457` `(q, r)` pairs (`15,320` `(q, r, i)` walks, 100% verified by `HeavyRetainedFast2752.py`)**:
   - Maximum single cell across all `15,320 × 168` accumulators: **`289` bits (`≤ 5` 64-bit GMP limbs measured)** vs **`53,760` bits (`840` limbs)** in `partialW 320` — a **`168×` limb-width reduction**!
   - Maximum 168-cell sum: **`289` bits (`< 320` bits measured)** across all `15,320` walks.
   - Walks executed across the entire `51`-cell `S1b` closure: **`15,320` `5`-limb `Array Nat` walks** vs `2 × 15,320 = 30,640` (`840`-limb + `5`-limb) `partialW` walks (or `2 × 33,662 = 67,324` if ungrouped per cell).

#### `C5+.1b`: `q`-Independent `UniversalRawMenus` (`352,211` records scattered ONCE, zero per-load `MenuShard` `eval%` files)

Observe in `src/Uniform2752InteriorBandSieveShortRef.lean` (`lines 150–175`) that `entries` (`352,211` `(BinKey × Profile)` deletion records), `binKeys` (`84,457` distinct `BinKey`s), and `(m, profilesOf k, col, fee * mult)` have **zero dependence on `q`, `r`, or `K_q`**. Load `q` enters solely at the final `mandatory (capsOf q K_q) img eta'` projection from `List Profile` to `Menu = List (Nat × Nat × Int)`.

1. **Universal pre-grouping (`Uniform2752RetainedFrontUniversalMenus.lean` + `3` universal shard files `UniversalMenuShard0..2.lean`, `7` columns each)**:
   Scatter `(stream col)` to depth `14` **once across the entire submission (`q`-independently)** and merge bins sharing identical `(m, dedup profiles)` within each `(col, m)` cell (`21 × 6 = 126` cells), producing `universalRawTable : Array (Array (List (List Profile × Nat)))`.
   - Exact measured size (`HeavyRetainedFast2752.py`, 100% verified): **`15,582` distinct `(m, List Profile)` groups** and **`32,429` `(col, m, List Profile × weight)` entries** total across all `21` columns (down from `352,211` raw records per load).
2. **Per-load projection (`menuTableOf (caps : List Nat)`)**:
   For each load `q ∈ 29..45`, `menuTableOf caps_q` maps `mandatory caps_q` and `mergeRows` over the `32,429` pre-grouped entries directly in memory at the top of load `q`'s hoisted `frontOk_q` check (`57,707` post-`mandatory` `(i, menu)` groups / **`155,697` `(col, weight)` entries measured across all `17` loads**, average `3,395` menus / `9,159` col-entries per load).
   - Eliminates **`16 × 352,211 = 5,635,376` scattered deletion records (`-94.1%` measured)** and **`82` `eval%` shard files (`85 → 3` files)**.

#### `C5+.1c`: All `14,649` greedy-minimal `220`-bit `(mask, cut)` splits fit in `ImageStreamCodec2752`

Across all `17` loads `q ∈ 29..45`, the `14,688` `b = false` triples collapse onto **`1,075` queried `(q, r, first)` front slots (`7,525` lane inequalities measured)**, and the `13,056` `b = true` triples collapse onto **`505` closed-form `(q, r, first)` slots (`O(1)` polynomial check, `< 0.5 s` total)**.
- Running the exact greedy-minimal pivot algorithm (`RetainedTablesFront2752.md` §2.1) across **all `7,525 / 7,525` lanes** (`HeavyRetainedFast2752.py`) yields **`14,649` splits total** (`1,765 × 1`, `4,403 × 2`, `1,350 × 3`, `7 × 4`) with **`max_cut_bits = 219 < 220` measured** (`0` overflows of the `220`-bit `Alias29.Streams.decode` codec; `417,697 B` raw binary = **`~492–515 KB` base-85 stream Estimated** across all `17` loads, `~29 KB`/load).
- Each load `q ∈ 29..45` runs **1 hoisted `decide +kernel` theorem `front_load_ok_q`** verifying all `20–28` rates (`partialArr` + `extraMat (menuTableOf caps_q)` + `split_ok` + `b = true` closed forms + `3 × 8 × 36 = 864`-entry `slotOf` dispatch), keeping `binsD 0..33`, `gapList`, and `universalRawTable` hot in `m_whnf_cache` across every rate of load `q` (`17` declarations total vs `3 × 457 + 2 × 17 = 1,405` declarations).

---

### 2.2 `C5+.2` — `17`-Load `S1b` `L3` Slab Architecture (`3.2 + 3.3` Concrete, Transport, and Selection)

To close all `51` unsplit 8-endpoint `B1-A` cells (`j < 36`) without a `51 × 30 = 1,530`-file explosion or `~5,859` `m_whnf_cache` flushes:

1. **Parameterize the `35` `L1b` modules (`97,905 B` measured on `Astra W23`) over `(q : ℕ) (w : WaveBook q)`**:
   `WaveBook q` packages `(cap_q, u_q, d_q, scans_q, valid_q, cyclic_q)` (`17` tiny witness records in one `src/Uniform2752LargeWaveBooks.lean` module, `~28–38 KB` Estimated, verified from `src/Alias29WaveNumbers.lean` by `1` `decide +kernel` theorem). All `727` `L1` `FirstCover` engine modules (`2.28 MB`) are then shared unmodified across all `51` cells.
2. **Group `L3` into `17` load slabs (`src/Uniform2752HeavyLoad29..45.lean` + `1` data stream module per load, `34` files total)**:
   Each load slab `q ∈ 29..45` bundles all `3` widths `k ∈ {0, 1, 2}` (`u = 16, 32, 64`) × `8` unsplit `B1-A` endpoints `e ∈ [1, 2, 3, 5, 8, 13, 20, 33]` × `36` dates `j < 36` (`1,632` supported `(k, e, j, b)` triples per load; `27,744` total across `17` loads) and executes **at most `4` hoisted `Array`-backed `decide +kernel` declarations per load (`68` declarations total across all `51` cells)**:
   - `front_ok_q`: all `20–28` rates and `1,632` front-sieve dispatches for load `q` (`§2.1`);
   - `transport_ok_q`: all `3 × 8 = 24` `(k, e)` `triplesOk` transport checks for load `q` in **1 declaration** (sharing `TransportCheck`'s `FN`/`FG` `JN`, `WN0..8` matrices in `m_whnf_cache` across all `24` `(k, e)` pairs instead of `24` separate files/declarations);
   - `selection_ok_q`: all `3 × 8 = 24` `(k, e)` `FrontSelect.selection_index` checks for load `q` in **1 declaration** using an `Array`-backed lookup table over unique `(c_t, Y)` tuples within load `q` (**`0` `SelectionTab*` `eval%` files vs `~187` files**, and **`459,544 → 325,090` unique `(q, c_t, Y)` polynomial evaluations = `1.414×` / `-134,454` `495`-column degree-`≤ 4` evaluations measured** in `task-2109`);
   - `concrete_ok_q`: all `3 × 8 × 9 = 216` 4-date `DateBlock` `Clipped.price_bound` checks + `firstOriginal` (`j < 26`) and `middleOriginal` (`26 ≤ j < 36`) budget comparisons for load `q` in **1 declaration** (sharing `Rank.Packed`'s `leaves0..7` and `box0..13` in `m_whnf_cache` across all `216` blocks instead of `216` separate `decide +kernel` subgoals).

---

### 2.3 `C5+.3` — `17`-Load Integer-Cleared `3.4 finalDate` Slabs + Integer-Cleared `3.1 sweepRetained` Slabs

#### `3.4 finalDate` (`408` cells $\to$ `17` per-load `decide +kernel` slabs)

In `8074f86ebd:src/HeavyEarlyFinal2752.lean`, `final_of_paired` takes:
```lean
checks : ∀ k : Fin 3, ∀ u : Fin 17, ∃ cut : ℕ, ∀ t : Fin 8,
  pairedTicks L k (u.val + 29) ⟨t.val + 36, by omega⟩ cut ≤ dateCap k (u.val + 29) (t.val + 36)
```
Instead of `408` individual `decide +kernel` theorems (or `51` per-`(k, q)` theorems executing `ℚ` arithmetic):

1. **Integer-cleared `pairedTicksNat`**:
   In `pairedTicks L k q p cut`, every summand `⌈groups (degrees p q) due i⌉₊` (`i : Fin 9`) has an exact known positive integer denominator `D(k, q, j) = 2^256 * W_den(k) * shortDen(j, q)` (`W k q = W_num(k, q) / W_den(k)` from `Alias29Pooled.lean`). Define `pairedTicksNat L k q p cut : ℕ` using `(num_i + D_i - 1) / D_i` in pure `ℕ` and prove `pairedTicksNat_eq : (pairedTicksNat L k q p cut : ℕ) = pairedTicks L k q p cut` once symbolically (`0` `ℚ.normalize` `Nat.gcd` calls across `408 × 9 = 3,672` ceiling summands).
2. **Hoist by load `q = u.val + 29 ∈ 29..45` (`17` declarations in `1–3` modules, `src/HeavyEarlyFinalSlabs2752.lean`)**:
   For each load `q ∈ 29..45`, evaluate **1 boolean certificate `checkFinalLoad L q cuts_q = true` by `decide +kernel`** looping first over `t : Fin 8` (`j = 36..43`) to precompute `shortRateArr := Array.ofFn (fun d => ...)` (`8` tables per load = **`136` `shortRate` builds across all `17` loads vs `408`, a `3.000×` measured reduction**), and simultaneously looping over `k : Fin 3` through `seed k q cut → layer28 → sharedPair → result` inside the same `decide +kernel` call so `m_whnf_cache` preserves every intermediate `ClosePool.Early` prefix state (**`6,120` `resume` layer steps across all `51` `(k, q)` pairs vs `16,524` uncached steps across `408` declarations, a `2.700×` measured reduction**).

#### `3.1 sweepRetained` (`78` cells in `neon-1`'s `Sweep{16,32,64}Ready2752.lean`)

`neon-1`'s `src/Sweep{16,32,64}Ready2752.lean` (`26d0541b08`, `862dae3998`, `1f150fe527`) already batches all `23 + 27 + 28 = 78` high-load rows (`5,284,316` ticks = `1,199,707 + 4,037,459 + 47,150` measured) into **`3` width-grouped `decide +kernel` theorems (`checkedRows`)**. One drop-in fast-kernel refinement inside `checkedRows` clears `W k q * (fastCharge q + rawSweepNum q / (2^176 * u^q)) ≤ sweepTicks k q` to the cross-multiplied `ℕ` inequality verified for all `78 / 78` rows by `HeavyRetainedFast2752.py`, eliminating `78` multi-hundred-bit `ℚ.normalize` `Nat.gcd` calls while keeping `Ready2752.Sweep{16,32,64}.checked` character-for-character unchanged.

---

## 3. Explicit `HeavyInputs` Glue Interface & File-Disjointness Contract

### 3.1 Exact Lean supplier glue (`src/Uniform2752HeavyInputsSupplier.lean`)

To ensure zero ambiguity when wiring into `src/Uniform2752FinalAssembly2752.lean` (`8b0dacbaa7`) on top of `B1-A` (`f137edc32d`):

```lean
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort

/-- Per-load `S1b` certificate covering all 3 widths `k : Fin 3` and both
`firstRetained` (`j < 26`) and `middleRetained` (`26 ≤ j < 36`) at load `q = u.val + 29`. -/
structure HeavyLoadCert (u : Fin 17) : Prop where
  first_ok : ∀ k : Fin 3,
    W k (u.val + 29) * ((∑ j ∈ Finset.range 26, prob (u.val + 29) (fun a r =>
      deepAt j k (u.val + 29) a r ∧
        MiddleBand.allowed (MiddleBand.physical k (u.val + 29)) a r)) +
      spillS (Event.width k) (u.val + 29)) ≤ firstPrice k (u.val + 29)
  middle_ok : ∀ k : Fin 3,
    W k (u.val + 29) * (∑ j ∈ Finset.Ico 26 36, prob (u.val + 29) (fun a r =>
      deepAt j k (u.val + 29) a r ∧
        MiddleBand.allowed (MiddleBand.physical k (u.val + 29)) a r)) ≤ midPrice k (u.val + 29)
  final_ok : ∀ k : Fin 3, ∀ t : Fin 8,
    W k (u.val + 29) * prob (u.val + 29) (deepAt (t.val + 36) k (u.val + 29)) ≤
      dateCap k (u.val + 29) (t.val + 36)

/-- Complete supplier witness discharging `LargePort.HeavyInputs` (census 3.1 to 3.4). -/
structure HeavyWitness : Prop where
  sweep16 : ∀ q, 46 ≤ q → q < edgeCut 0 → Ready2752.Sweep16.weightedUpper q ≤ sweepTicks 0 q
  sweep32 : ∀ q, 46 ≤ q → q < edgeCut 1 → Ready2752.Sweep32.weightedUpper q ≤ sweepTicks 1 q
  sweep64 : ∀ q, 46 ≤ q → q < edgeCut 2 → Ready2752.Sweep64.weightedUpper q ≤ sweepTicks 2 q
  loads   : ∀ u : Fin 17, HeavyLoadCert u

theorem heavyInputs_of_witness (W : HeavyWitness) : HeavyInputs := ...

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
```

Each `HeavyLoadCert u` (`u : Fin 17`, `q = u.val + 29`) is discharged independently by `Uniform2752HeavyLoad<q>.lean` (`first_ok` via `FirstCover.first_row`, `middle_ok` via `FirstCover.middle_row`) + `HeavyEarlyFinalSlabs2752.lean` (`final_ok` via `RouteDigits.final_of_paired`), and `sweep16/32/64` are discharged directly by `neon-1`'s `Ready2752.Sweep{16,32,64}.checked`.

### 3.2 Zero file overlap with in-flight cuts

| In-Flight Cut / Owner | Modules Touched | Overlap with `HeavyRetainedFast2752` |
|---|---|---|
| `C1` (`PairedHighFast`, `neon-3`) | `src/Uniform2754PairedHigh*` | **0 files** |
| `C3` (`Alias29CheckFast`, `neon-2`) | `src/Alias29Check*`, `src/Alias29Session*` | **0 files** |
| `C4+` (`LateFast2752` `v2`, `neon-3`) | `src/Uniform2754Late*`, `src/Uniform2752LatePort.lean` | **0 files** |
| `C7+` (`ReaderPack41`, `neon-3` / `carbon-2`) | `generators/ReaderPack41.py` (packaging pass) | **0 source files** (all `HeavyLoad29..45` slabs stay `< 250 KB` raw and `< 3.5 GiB` Estimated RSS, well below `PackingPlan2752` Tier A `T_mutex`) |
| `C8` (`RankCertFast2752`, `neon-3` audit) | `src/Uniform2752FinalPProductRankCert*` | **0 files** |
| `B1-A` (`neon-2-b1a-unsplit-heavy`) + `Sweep{16,32,64}` & `S1b` (`neon-1`) | `src/Uniform2752Large{Direct,OriginalCaps}.lean`, `src/Sweep{16,32,64}Ready2752.lean`, `FirstCover` `S1b` | **Direct clean consumer/extension**: consumes `B1-A` and `Ready2752.Sweep{16,32,64}.checked` unchanged and supplies the fast load-grouped `L2/L3` + `3.4` kernel layout for `S1b` |

---

## 4. Measured vs Estimated Savings Ledger (Time, Bytes, Files, Peak RSS)

All Lean wall-time and Lean RSS intervals below are **`Estimated` (unmeasured in Lean)** pending 2-CPU Linux arm64 VM calibration; all workload counts, bit-widths, split counts, and `origin/main` / git-tree byte sizes are **`Measured`** and deterministically verified by `docs/reduction/scripts/HeavyRetainedFast2752.py`.

### 4.1 Sub-component savings breakdown (`+72 MB` 22-input supplier side)

| Sub-cut | Baseline (`S1b` / `3.1` / `3.4` without `C5+` fast kernel) | `HeavyRetainedFast2752` (`C5 + C5+`) | Workload / Limb Reduction (**Measured**) | Raw Bytes & Public File Delta | Checked Wall-Time Effect vs `TimeBudget2752` `v3` (**Estimated, unmeasured in Lean**) | Peak Worker RSS (**Estimated, unmeasured in Lean**) |
|---|---|---|---|---|---|---|
| **`C5+.1a` · `168`-slot `Array Nat` `partialArr`** (`3.2+3.3` `L2` main walk) | `partialW 320` (`53,760`-bit = `840`-limb `Nat` shifts) + separate `safeRate` `partialW 0` (`30,640` walks across `457` `(q, r)` pairs, or `67,324` per-cell) | Single-pass `168`-slot `Array Nat` (`15,320` walks, `17` hoisted `decide +kernel` decls) | **`840 → ≤ 5` limbs (`289` bits max measured, `168×` narrower)**; **`2.00×` walk cut** (`safeRate` eliminated) | Retires `8,262,560 B` (`32` dead `ColData`/`SetsData`/`ShortData`/`Pieces` files measured on `origin/main`) + `4.91 MB` `BinsData` (`NineBins`) | Locks in `v3` `C5` (`5,500–9,700 s`) + **`-550 to -1,050 wall s` NEW (`C5+`)** | **`1.8–3.2 GiB`** (down from `2.9–6.5 GiB` on `53,760`-bit `Nat` heaps) |
| **`C5+.1b` · `UniversalRawMenus`** (`3.2+3.3` `L2` extra sieve) | `17 × 5 = 85` per-load `MenuShard` `eval%` + `decide +kernel` files scattering `17 × 352,211 = 5,987,587` records | `3` `q`-independent `UniversalMenuShard0..2` files (`352,211` scattered once $\to$ `15,582` groups / `32,429` entries) + in-memory `menuTableOf caps_q` (`57,707` menus) | **`5,987,587 → 352,211` scattered records (`-94.1%` measured)**; `14,649` splits all `≤ 219 < 220` bits measured | **`-82` files** (`85 → 3` shards); `17`-load splits fit in **`492–515 KB` Estimated** base-85 (`417,697 B` raw binary measured) | **`-150 to -300 wall s` NEW (`C5+`)** | **`1.4–2.2 GiB`** (`7` cols/shard, `Elab.async = false`) |
| **`C5+.2` · `17`-load `S1b` `L3` slabs + `(c, Y)` cache** (`3.2+3.3` `L3`) | `51` per-cell suites (`~1,530` files, `1,010` `(k, q, r)` sieve runs, `~5,859` `decide +kernel` decls, `459,544` `price` runs) + `HeavyFirstMiddle2752` (`720` mods = `1,928,814 B` measured) | `17` load slabs (`34` files, `457` `(q, r)` sieve runs, `68` hoisted `decide +kernel` decls, `325,090` cached `(q, c, Y)` runs, `0` `SelectionTab*` files); retires `HeavyFirstMiddle2752` | **`1,010 → 457` rates (`2.210×`)**; **`459,544 → 325,090` selection runs (`1.414×`)**; **`86.2×` fewer `m_whnf_cache` flushes** | Retires **`-1,928,814 B` (`-720` mods measured)** of `HeavyFirstMiddle2752`; total `51`-cell `S1b` footprint **`4.95–6.35 MB` Estimated** across `~42–52` new files (vs `~1,530` per-cell files) | **`-200 to -350 wall s` NEW (`C5+`)** | **`2.0–3.5 GiB`** (`Elab.async = false`) |
| **`C5+.3` · `17`-load integer-cleared `3.4 finalDate` + `3.1` integer clear** | `408` rational `pairedTicks` checks (`16,524` `ClosePool.Early.resume` steps, `408` `shortRate` builds, `3,672 + 78` `ℚ.normalize` `gcd` calls) | `17` per-load integer-cleared `checkFinalLoad` `decide +kernel` slabs (`1–3` files) + integer-cleared `checkedRows` in `Sweep{16,32,64}Ready2752` (`3` files) | **`16,524 → 6,120` `resume` steps (`2.700×` measured)**; **`408 → 136` `shortRate` tables (`3.000×` measured)**; **`3,750 → 0` `ℚ` `gcd` calls** | **`1–3` files** (`25–45 KB` Estimated) for `3.4` (`-15` to `-48` files vs per-cell sharding); `0` net files on `3.1` (`3` files) | **`-100 to -200 wall s` NEW (`C5+`)** | **`1.2–2.4 GiB`** (`Elab.async = false`) |
| **Total `HeavyRetainedFast2752` (`C5 + C5+`)** | `29.44 MB` `(1, 29)` cone + `1.93 MB` `HeavyFirstMiddle` + naive `51`-cell / `408`-cell scaling | Unified fast-kernel supplier for **all four `HeavyInputs` (`3.1`–`3.4`)** | All `27,744` `S1b` triples + `457` rates + `7,525` splits + `78` sweep rows verified unsampled | **`-24.8 to -26.4 MB` raw net vs `(1, 29)` cone + `core_50` (`-720` `HeavyFirstMiddle` mods retired; `~46–58` total heavy supplier files)** | Locks in `v3` `C5` (`5,500–9,700 s`) + **`-1,000 to -1,900 wall s` NEW (`C5+`)** | **`≤ 3.5 GiB` Estimated** per worker (`Elab.async = false`) |

---

### 4.2 Cumulative Venue Wall-Time Trajectory Against the `34,500 wall s` Slow-Runner Design Gate

All venue wall-time intervals below include **2-CPU `lake build Solution` (`Elab.async = false`, `debug.skipKernelTC = true`) + 1-CPU `lean4export` (`×2`) + 1-CPU serial `comparator` replay (`enable_nanoda: false`)** under `CPUAffinity="0 1"`, `MemoryMax = 24 GiB`, `MemorySwapMax = 0`, and are **`Estimated` (unmeasured end-to-end in Lean)** pending the in-flight 2-CPU Linux VM calibration runs:

| Forecast Stage | Total Venue Wall Time (**Estimated**) | Pessimistic Margin vs `34,500 s` Design Gate | Pessimistic Margin vs `36,000 s` Hard Cap | Status |
|---|---:|---:|---:|---|
| `TimeBudget2752` `v3` post-`C1..C7` baseline (`971b4507e9`) | `22,590–37,690 wall s` | `-3,190 s` (over gate) | `-1,690 s` (over cap) | Adopted baseline of record |
| `+ C7+` Mode S2 `skipKernelTC` (`bramcohen/neon-3-readerpack-s2`, `-1,300 to -2,100 s`) | `21,290–35,590 wall s` | `-1,090 s` | `+410 s` | Lean branch pushed (`neon-3`) |
| `+ C4+` `LateFast2752` `v2` (`bramcohen/carbon-1-late-fast-v2`, `-1,200 to -2,100 s`) | `20,090–33,490 wall s` | `+1,010 s` | `+2,510 s` | Audited & accepted; `neon-3` writing Lean (`neon-3-LateFastEndDP`) |
| `+ C8` `RankCertFast2752` (`bramcohen/carbon-1-rankcert-fast`, `-1,500 to -2,800 s`) | `18,590–30,690 wall s` | `+3,810 s` | `+5,310 s` | In short audit (`neon-3`) |
| **`+ C5+` `HeavyRetainedFast2752` (this note, `-1,000 to -1,900 s`)** | **`17,590–28,790 wall s`** | **`+5,710 s` below `34,500 s` gate** | **`+7,210 s` below `36,000 s` cap** | Ready for audit & `neon-1` / worker rollout |
