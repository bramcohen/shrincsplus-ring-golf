# Heavy Byte Study (`docs/reduction/HeavyBytes2752.md`)

**Branch**: `bramcohen/neon-1-heavy-s1b` @ `40180ff98a` (base before Heavy: `2e6b1b91ab`).
**Scope**: Stages 1–2 only (measure, then design; **no Lean changes** until approved).
**Metric**: Submission cap in `PackageLimits2752.md` is **33,554,432 bytes (32 MiB) raw uncompressed `.lean` source bytes** across `≤ 1000` entries (`Solution.lean` + `claim.json` + `≤ 997` helper `.lean` files).

---

## (a) Exact Byte Breakdown of Heavy (`src/` delta since `2e6b1b91ab`)

Total Heavy delta currently on `bramcohen/neon-1-heavy-s1b`: **738 files, 11,646,849 B raw** (`11.11 MiB`; jointly `zlib -9` = `3,646,327 B`, `xz -6` = `2,044,708 B`, `2,930` `eval%` calls).

> **Reconciliation with `neon-3`'s `13.27 MB` figure**: On `bramcohen/neon-1-heavy-s1b`, `Uniform2752S1bLoad*Data.lean` is **4.51 MB** across 17 load-slab files (not 8.7 MB — `C5+.2` already grouped the 51 cells into 17 load slabs and packed `splitStream` in Base85). Adding `FinalDate` (`1.64 MB`) + `Sweep*` (`4.62 MB`, including `SweepDonorCert*` `2.43 MB`, `SweepDirected*` `0.79 MB`, `SweepWaveBooks` `0.41 MB`, `SweepTransfer*` `0.36 MB`, `SweepReady/PriceEight` `0.38 MB`, and proofs) + `S1b*` (`5.10 MB`) gives **11.65 MB raw** total (plus ~20–30 KB when `Uniform2752SweepDonor.lean` is added).

### Breakdown by File Family

| Family | Files | Raw B | `zlib` B | `xz` B | `eval%` | Primary Content Kind |
|---|---:|---:|---:|---:|---:|---|
| 1. `S1bLoad*Data` (`3.2–3.3`) | 17 | 4,505,018 | 1,731,775 | 1,210,240 | 2,855 | 3.15 MB raw hex + 0.49 MB Base85 `splitStream` + 0.87 MB `def`/wrapper boilerplate |
| 2. `SweepDonorCert*` (`3.1.2`) | 3 | 2,430,697 | 801,719 | 207,920 | 0 | 1.52 MB `EarlyRootData` + 0.66 MB `rho88` hex + 0.10 MB `P,g` + 0.15 MB syntax |
| 3. `FinalDate` + upstream `Heavy*` (`3.4`) | 613 | 1,636,662 | 327,495 | 239,652 | 67 | 601 small files (~2.6 KB avg): proofs + `RetainedRankPacking` (170 KB) + headers |
| 4. `SweepDirected*` (`3.1.3`) | 4 | 787,402 | 257,852 | 88,492 | 0 | 728 KB `SweepParams` literals (**100% duplicate of `SweepDonorCert*`**) + 59 KB code |
| 5. `SweepOther*` (`3.1`) | 11 | 650,768 | 115,115 | 73,668 | 0 | `SweepWaveBooks` (**412 KB**: 344 KB `u,d` hex + 68 KB `xs`) + 238 KB proofs |
| 6. `S1bLoad*Proof` (`3.2–3.3`) | 17 | 455,083 | 19,166 | 9,172 | 0 | **99% copy-pasted per-load proof boilerplate** (27 KB × 17 loads) |
| 7. `SweepReady` + `PriceEight` (`3.1.1/4`) | 4 | 384,162 | 204,771 | 183,308 | 0 | 10,687 hex literals (`147 KB` bin) + rational table wrappers |
| 8. `SweepTransfer*` (`3.1.2`) | 3 | 364,279 | 101,648 | 47,772 | 0 | `SweepTransferGraph` (**331 KB**: 36,459 DAG edges) + 33 KB code/proofs |
| 9. `S1bCore/All` (`3.2–3.3`) | 9 | 135,521 | 30,620 | 27,008 | 8 | Shared `S1b` checkers, rank packing, wire proofs |
| 10. `LargeSweep*` + `HeavyInputs` | 12 | 24,334 | 6,493 | 6,424 | 0 | Sweep bridge + final assembly |
| **TOTAL (jointly compressed)** | **738** | **11,646,849** | **3,646,327** | **2,044,708** | **2,930** | **~8.56 MB literal tables, ~1.45 MB proofs, ~1.64 MB boilerplate/headers** |

### Breakdown of `S1bLoad*Data` (4,505,018 B) by Def Family

| Def family in `S1bLoad*Data` | Raw B | Raw Hex B | Binary B | Base85(bin) B | Base85(`zlib`) B | Notes |
|---|---:|---:|---:|---:|---:|---|
| `prices*` (17×3×8) | 1,075,954 | 957,244 | 478,622 | 598,278 | 313,938 | `eval% List.zipWith decodeDate [0x...]` |
| `headersData` (17) | 877,302 | 873,936 | 436,968 | 546,210 | 285,398 | Single huge `0x...` `Nat` per load |
| `front*` (17×3×~36) | 619,959 | 547,238 | 273,619 | 342,024 | 229,898 | ~35% are identical default constant `0x3000...0c00...` |
| `splitStream` (17) | 491,181 | — | — | — | **490,518** | Already LZ77 + Base85 via `ImageStreamCodec2752` |
| `blockDict` (17) | 455,798 | 454,064 | 227,032 | 283,790 | 108,028 | Single huge `0x...` `Nat` per load (high LZ77 ratio) |
| `early` + `middle` (17) | 349,752 | 322,956 | 161,478 | 201,849 | 154,781 | Per-load `Item` hex literals |
| `rates*` + `entries*` + `words*` + wrappers | 635,072 | — | — | — | — | Per-cell `def` boilerplate + `eval%` calls |
| **Total `S1bLoad*Data`** | **4,505,018** | **3,144,995** | **1,579,608** | **1,974,510** | **1,167,879** (+491 KB `splitStream`) | |

---

## (b) Cheapest Kernel-Checked Encoding per Big Family (Zero New Math)

Every design below is **100% lossless** (exact same mathematical certificates and `decide +kernel` verification; no `native_decide`, no new axioms, no security room spent).

### 1. `SweepDonorCert{16,32,64}` (`2,431 KB` → **`~15–40 KB`**, saving **`2.39–2.42 MB` raw**)
- **Technique (Computable Generation, C1e-style)**: Currently stores 22,464 `EarlyRootData` tuples (`1.52 MB`) and 27,456 88-bit `rho88` hex literals (`0.66 MB`). **Every single `rIdx`, `h`, `A[0..7]`, and `rho88[0..43]` is deterministically computable in Lean from `(q, P[0..45])` + `ratioTable` (`38 KB`)**:
  - `rMax(t) = max_{j<10} P[t+j]` → lookup `(rMax, deg)` in `ratioTable` gives `(M, one, rNum, rDen)`.
  - `h` = `d`-th integer root via 25-step binary search (`upper_root`), `A[0..7]` = 8 integer `ceildiv`s.
  - `rho88[t]` = `ceildiv(N * 2^88, (2048 * c)^d)` for `t < 36`, and `ceildiv((P[t]+P[t+1])*2^88 + complete*2048, 2048)` for `36 ≤ t < 44`.
- **What remains stored**: ONLY `P[0..45]` (46 bytes, all `< 150`) + `g` (1 byte, all `< 256`) per triple × 624 triples = **29,328 bytes binary** → **36,660 B Base85(raw)** or **7,417 B Base85(LZ77)** (via `ImageStreamCodec2752`).
- **Kernel check**: One `decide +kernel` per width (`16, 32, 64`) checks the computed `TripleCertData` against `checkTripleSelection` and `checkTripleTransferDAG` (unchanged!).
- **Estimated saving**: **2.39–2.42 MB raw** (~98.5% reduction).
- **Extra build time**: **+2–6 s total** (~1–2 s per width file; actually saves ~3 s of Lean parser/elab time on 2.4 MB of literal ASTs, so net ~0 to +3 s).

### 2. `SweepDirected{16,32,64}` (`787 KB` → **`~62 KB`**, saving **`~725 KB` raw**)
- **Technique (Drop Per-Cell Duplication)**: All 624 `SweepParams` (`P[0..10]`, `rho[0..43]`, `g`) in `SweepDirected{16,32,64}.lean` (`728 KB`) are **100% derived from `SweepDonorCert`** (`sp.P[b] = max(P[4b..4b+3])`, `sp.rho = rho88`, `sp.g = g`).
- **What remains**: `Uniform2752SweepDirected.lean` (`59 KB` code) + 3 tiny theorem files (`~3 KB` total) calling `checkRowBrackets` on the derived `SweepParams`.
- **Estimated saving**: **~725 KB raw** (~99.6% of data files).
- **Extra build time**: **−1 to 0 s** (faster: eliminates parsing 728 KB of duplicate literals).

### 3. `S1bLoad*Data` (`4,505 KB` → **`~1.85–2.10 MB`**, saving **`~2.40–2.65 MB` raw**)
- **Technique (Base85 + LZ77 via existing `ImageStreamCodec2752` + Collapse Boilerplate)**:
  - All 6 raw-hex families (`prices*` `957 KB`, `headersData` `874 KB`, `front*` `547 KB`, `blockDict` `454 KB`, `early` `228 KB`, `middle` `95 KB` = `3,145 KB` raw hex = `1,580 KB` binary) are currently emitted as uncompressed `0x...` hex literals (`2.00` chars/byte).
  - Packing them with the **already-imported `ImageStreamCodec2752` LZ77 + Base85 codec** shrinks `3,145 KB` hex to **`1,168 KB` Base85(LZ77)** (measured per-load: `1,167,547 B`; cross-load: `1,167,879 B` — per-load is already optimal so parallel per-load builds are preserved!).
  - Collapsing the ~168 per-cell `def front*` / `def prices*` / `def rates*` / `def entries*` / `def words*` declarations per load into a single indexed array/unpacker per load eliminates **`~420–500 KB`** of `def` boilerplate AND reduces `2,855` `eval%` calls to **`~17–51`** `eval%` calls.
- **Estimated saving**: **~2.40–2.65 MB raw** (measured hex→Base85(LZ77) = `1.98 MB`, plus `0.42–0.67 MB` boilerplate/default-`front` dedup).
- **Extra build time**: **+5–15 s total across 17 parallel load files** (~0.5–1.5 s per load for LZ77+Base85 decode in `eval%`, largely offset by eliminating 2,800 individual `eval%` elaborations).

### 4. `S1bLoad*Proof` (`455 KB` → **`~35 KB`**, saving **`~420 KB` raw**)
- **Technique (Drop Per-Load Duplication)**: All 17 files are 99% identical copy-pasted 27 KB proof skeletons (jointly `9.2 KB` in `xz`!). Factor the body into one parameterized lemma in `Uniform2752S1bCheckFast.lean`, leaving 17 thin `~1.5 KB` instantiations.
- **Estimated saving**: **~420 KB raw** (~92% reduction).
- **Extra build time**: **−2 to 0 s** (faster).

### 5. `Uniform2752SweepWaveBooks.lean` (`412 KB` → **`~55–90 KB`**, saving **`~320–355 KB` raw**)
- **Technique (Base85 + LZ77)**: `344 KB` of `u, d` hex literals (`116 KB` binary) packs to **`40,152 B` Base85(LZ77)** (measured). Compressing `xs` witness lists (`68 KB` → `~15–20 KB`) brings the whole file to **`~55–90 KB`**. (Alternatively, computing `u, d, xs` in Lean saves ~395 KB but adds ~5–15 s of kernel search; Base85+LZ77 is near-instant.)
- **Estimated saving**: **~320–355 KB raw**.
- **Extra build time**: **+0.2–0.5 s**.

### 6. `Uniform2752SweepTransferGraph.lean` (`331 KB` → **`~6 KB`** computable OR **`~115 KB`** Base85-LZ)
- **Option A (Computable in Lean, C1e-style)**: `plainDAG` (`8,937` edges) and `guardDAG` (`27,522` edges) are 100% deterministically computable from `columnsAt` by deduplicating the 10-layer suffix tree.
  - **Saving**: **~325 KB raw**; **Extra build time**: **+2–6 s** (once, universal for all 624 triples).
- **Option B (Base85 + LZ77)**: Pack the edge tables as binary delta-coded Base85(LZ77) (`~115 KB`).
  - **Saving**: **~215 KB raw**; **Extra build time**: **+0.2–0.5 s**.

### 7. `Sweep{16,32,64}Ready2752` + `PriceEightReady2752` (`384 KB` → **`~200 KB`**, saving **`~184 KB` raw**)
- **Technique (Base85 + LZ77)**: Pack the 10,687 hex literals (`147 KB` bin → `184 KB` Base85(LZ77)) into a single decoded array per file.
- **Estimated saving**: **~150–185 KB raw**.
- **Extra build time**: **+0.5–1.5 s**.

### 8. `FinalDate` + upstream `Heavy*` (`1,637 KB`, 613 files → **`~1.05–1.25 MB`**, saving **`~400–600 KB` raw**)
- **Technique (File/Header Merging + `RetainedRankPacking` Base85)**: Merging the 601 tiny `~2.6 KB` files (already required by the `≤ 997`-file submission cap) strips `~350–500 KB` of repeated `import`/`open`/`namespace`/`set_option` headers; Base85-packing `Uniform2752RetainedRankPacking.lean` (`170 KB`, 64 `eval%`) saves another `~80–100 KB`.
- **Estimated saving**: **~400–600 KB raw**.
- **Extra build time**: **0 s** (part of submission packaging).

---

### Summary Table (Lossless, Zero New Math)

| Family | Current Raw | Target Raw | Raw Saved | Extra Build Time | Method |
|---|---:|---:|---:|---:|---|
| `SweepDonorCert*` | 2,431 KB | 15–40 KB | **2.39–2.42 MB** | +2–6 s | Computable `A,h,rho88` + Base85 `P,g` |
| `S1bLoad*Data` | 4,505 KB | 1,850–2,100 KB | **2.40–2.65 MB** | +5–15 s | `ImageStreamCodec2752` Base85(LZ) + dedup `def`s |
| `SweepDirected*` | 787 KB | 62 KB | **0.72 MB** | −1–0 s | Derive `SweepParams` from `SweepDonorCert` |
| `S1bLoad*Proof` | 455 KB | 35 KB | **0.42 MB** | −2–0 s | Factor 17 copy-pasted proofs into 1 lemma |
| `FinalDate` + `Heavy*` | 1,637 KB | 1,050–1,250 KB | **0.40–0.60 MB** | 0 s | Header/file merging + `RankPacking` Base85 |
| `SweepWaveBooks` | 412 KB | 55–90 KB | **0.32–0.36 MB** | +0.2–0.5 s | Base85(LZ) on `u, d, xs` |
| `SweepTransferGraph` | 331 KB | 6–115 KB | **0.22–0.33 MB** | +0.2–6 s | Computable DAG (or Base85(LZ)) |
| `SweepReady/PriceEight` | 384 KB | 200–230 KB | **0.15–0.18 MB** | +0.5–1.5 s | Base85(LZ) on hex tables |
| Other (`S1bCore`, `Sweep` proofs) | 705 KB | 680 KB | 0.02 MB | 0 s | Keep as-is |
| **TOTAL Heavy** | **11.65 MB** | **~3.9–4.6 MB** | **~7.0–7.8 MB (~63%)** | **+6–28 s** | **100% lossless, zero new math** |

---

## (c) Does Any Saving Need New Math?

**No new math is needed to remove ~7.0–7.8 MB raw (~63%) from Heavy.** All 8 items above are strictly lossless encodings or removal of cross-file duplication (`SweepDirected*` duplicating `SweepDonorCert*`, `S1bLoad*Proof` repeating 17 copies of the same 27 KB proof, `SweepDonorCert*` storing deterministically computable `A, h, rho88`, and `S1bLoad*Data` storing 3.15 MB of uncompressed hex instead of LZ77+Base85).

### Optional Future Math-Spending Savings (Only If Needed After Lossless Pass)
After the lossless pass, the only irreducible high-entropy data remaining in Heavy is **`S1bLoad*Data` (`~1.66 MB` of Base85-LZ: `491 KB` `splitStream` + `1,168 KB` `prices/headersData/front/blockDict/early/middle`)**. Shrinking that further by **`~0.6–1.0 MB`** would require spending security room (route to a carbon only if global submission size still exceeds 32 MiB after all pools apply lossless packing):
1. **Load-grouped / conservative `S1b` certificates (`3.2–3.3`)**: Use a single shared `(prices, front, headersData)` certificate across pairs of adjacent loads `(2k, 2k+1)` (halving the 17 load tables to ~9, saving `~0.5–0.7 MB`), trading a small increase in `firstRetained + middleRetained` bill against the `71358/100` `hH1` margin.
2. **Coarser `splitStream` quantization**: Round split cutpoints to coarser grids / fewer splits per slot (`491 KB` → `~200–250 KB`, saving `~0.25 MB`), again spending `hH1` margin.
3. **Coarser `Sweep` brackets (`3.1`)**: Not worthwhile — after items 1 & 2 above, ALL of `Sweep` data (`SweepDonorCert` + `SweepDirected` + `SweepWaveBooks` + `SweepTransferGraph`) is already down to **`~80–240 KB`** total!
