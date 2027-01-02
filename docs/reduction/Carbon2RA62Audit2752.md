# Independent Audit of `RA-62` (`c1142d121e`, `c8706823ba`, `c817754c64`, and `c26fdd40e9`)

Auditor: `carbon-2` (`worker-c2`)
Replay script: [Carbon2RA62Audit2752.py](scripts/Carbon2RA62Audit2752.py)

## Summary Verdicts

All four commits are ancestors of `origin/bramcohen/bundle-0101e` (`1aac672a7dab871296b68ac87e17e75f8b93ef83`), touch `0` `src/ShrincsGolf*` files, pass `prescan.py` (`0` `FLAG` lines), contain `0` forbidden keywords / `0` string-literal comment tokens / `0` typeless `theorem` declarations, and have **100% (`337 / 337`) of their modified modules in `surviving_core`** (retained under both `d495f8e947` RP-1 and the closing-set provider/signer omissions, so `0 B` is double-counted with closing-set cuts).

| Commit | Scope | Verdict | Measured Raw / Unrenamed-R1 Body Delta | Reachability & Closing-Set Retention |
|---|---|---|---|---|
| `c1142d121e658ed3e7f51ff394b3245403f2ee84` | `70` `src/ShrinkTrimB*Slice2752.lean` files (`274` row theorems, `1,250` deleted chunk lemmas) | **SOUND** | **`-206,121 B` raw** (`355,011 -> 148,890 B`) / **`-196,170 B` R1 body** (`326,912 -> 130,742 B`) | `70 / 70` live in two-root, `ALT`, RP-1 (`d495f8e947`), and `surviving_core` |
| `c8706823baa3268cb9f784651ff48a3dcf948cbb` | `src/ShrinkMaskCut2752.lean` + `198` `src/Uniform2754PairedLowWidthRun*Closed2752.lean` files (`654` part theorems) | **SOUND** | **`-99,729 B` raw** (`433,800 -> 334,071 B`) / **`-97,673 B` R1 body** (`375,510 -> 277,837 B`) | `199 / 199` live in two-root, `ALT`, RP-1 (`d495f8e947`), and `surviving_core` *(further compacted in `eebe6c0342` under `RA-64`; do not sum overlapping deltas)* |
| `c817754c64f3e0603e728a82fabc42e5ff241ce4` | `RS-68`: `src/Alias29CachedDefs.lean` + `41` `src/Alias29CachedCheck00..40.lean` files (`31` quad + `10` 16-leaf) | **SOUND** | **`-27,781 B` raw** (`63,676 -> 35,895 B`) / **`-26,729 B` R1 body** (`59,658 -> 32,929 B`) | `42 / 42` live in two-root, `ALT`, RP-1 (`d495f8e947`), and `surviving_core` |
| `c26fdd40e9722e647e89b288562d571ed2a2e2d5` | `RS-62` rebased: `src/Uniform2752InteriorPairFastEval2752.lean` + `25` `src/Uniform2752InteriorPairAll75_q4..28.lean` files (`75` pairs) | **SOUND** | **`-44,321 B` raw** (`135,225 -> 90,904 B`) / **`-40,992 B` R1 body** (`122,752 -> 81,760 B`) | `26 / 26` live in two-root, `ALT`, RP-1 (`d495f8e947`), and `surviving_core` |

---

## 1. `c1142d121e658ed3e7f51ff394b3245403f2ee84` (`ShrinkTrimB*Slice2752`)

- **Helper & proof-tree verification:** Each of the `70` `ShrinkTrimB*Slice2752.lean` modules introduces file-local `private abbrev C (r : Nat) (hs : List Nat) := Direct.cells <ans> <cap> r hs = true`, `private abbrev A {r a b} (p : C r a) (q : C r b) : C r (a ++ b) := Direct.cells_append p q`, and `private abbrev K (r : Nat) (hs : List Nat) (h : C r hs) := h`.
- **Exact statement & leaf preservation:** All `274` public `theorem r<r> : Direct.row <ans> <cap> <r> <N> = true` declarations keep identical names and types; every non-empty `A`/`K` proof tree flattens to the exact list `[0, 1, ..., N - 1]` and matches the deleted `1,250` `r<r>h<k>` chunk sequences element-for-element (`N = 0` rows preserve `:= rfl`).
- **Closure & scanner hygiene:** `0` dangling references to any deleted `r<r>h<k>` theorem across all importers in the repository; `0` scanner/comment/typeless-theorem violations.

## 2. `c8706823baa3268cb9f784651ff48a3dcf948cbb` (`ShrinkMaskCut2752` + `PairedLowWidthRun*Closed2752`)

- **Helper soundness (`src/ShrinkMaskCut2752.lean`):** Adds `abbrev F (mask : Nat) (B : Tape.Broad) (lo n : Nat) : Prop := fitsSlice mask B lo n = true`, `abbrev P ... (h : F mask B lo n) (ok : lo + n ≤ 9 := by decide) : FastRows.test B (offers mask B) lo n = true := slice_of_fits h ok`, and `abbrev M := @fits_merge` inside `Alias29.PairLite.MaskColumns`.
- **Client verification (`198` `Closed2752` files = `192` monolithic + `6` split-rows):**
  - Across all `192` monolithic modules, `mask`, `offers`, `enormous`, `result`, and the type of `broadOK` are bit-for-bit unchanged (`wideFits` is inlined into `MaskColumns.wide_of_fits (by decide +kernel)`).
  - Across all `198` modules, every `fits<k>` becomes `private theorem f<k> : F mask raw <lo> <n>` with identical `(lo, n)` (`lo + n ≤ 9`) and identical RHS proof, all `654` `theorem part<k> : test raw offers <lo> <n> = true` keep identical statements via `P f<k>`, and every `theorem digits : coherentCheck offers = true` either merges `M` leaves spanning `[0, 9)` (`192` files) or preserves the `coherent_of_fits` split proof (`6` files).
  - Namespace-aware scan across all importers confirms `0` dangling external references to deleted `wideFits` or `fits<k>` declarations (sibling `*Wide2752` modules define their own local `wideFits` in distinct namespaces).

## 3. `c817754c64f3e0603e728a82fabc42e5ff241ce4` (`RS-68`: `Alias29CachedDefs` + `Alias29CachedCheck00..40`)

- **Helper soundness (`src/Alias29CachedDefs.lean`):** Adds `Cache.valid_of_8` (`valid_of_halves (valid_of_quad ...) (valid_of_quad ...)`) and `Cache.valid_of_16` (`valid_of_halves (valid_of_8 ...) (valid_of_8 ...)`) covering all `2^3 = 8` and `2^4 = 16` binary `.left`/`.right` paths in lexicographic bit order.
- **Client verification (`41` `Alias29CachedCheck00..40` files):** Verified all `31` 4-leaf files (`Cache.valid_of_quad`) and `10` 16-leaf files (`Cache.valid_of_16`) had exact binary `.left`/`.right` leaf order `0..2^d - 1` in `c817754c64^` and preserve every `theorem tab<N>ok : tab<N>.valid` statement identically while deleting `284` `private theorem q*` declarations (`Elab.async false` and `maxHeartbeats 90000000` retained).

## 4. `c26fdd40e9722e647e89b288562d571ed2a2e2d5` (`RS-62` rebased: `InteriorPairFastEval2752` + `InteriorPairAll75_q4..28`)

- **Helper soundness (`src/Uniform2752InteriorPairFastEval2752.lean`):** `theorem pairBound_of_cached` takes `hs : s = sieveCacheFast q` and `hc : c = coverCache q` (`rfl` at call sites) and rewrites `pairY_fastJointKernelCached_eq k q, ← hs, ← hc` into `pairBound_of_nat`, avoiding repeated unfolding of `sieveCacheFast q` / `coverCache q` across `k ∈ {0, 1, 2}` while keeping a single kernel `decide +kernel` check per `(k, q)` pair.
- **Client verification (`25` `Uniform2752InteriorPairAll75_q4..28` files):** Across all `75 / 75` pairs (`q = 4..28`, `k = 0, 1, 2`), every public `theorem pair_<k>_<q>` preserves its exact rational inequality statement and exact hex constants `(a, b)`, and `0` dangling references exist to the `150` deleted `pair_cached_<k>_<q>` / `pair_nat_<k>_<q>` helpers across the repository.
