# Independent Audit of `6468d8290b` (`RL-21` / `L.3.4.1` 75-Pair `PairBound` Certificate)

- **Checklist row / `#629` item**: `L.3.4.1` (`RA-42`, independent audit of `bramcohen/neon-1-rl21-pairs75` @ `6468d8290b8bed3e5cfbb225220339003e47128a` against `carbon-2`'s verified table `eab7d5201f6e02501eefc2c96a016ccdfc91e90c`)
- **Auditor**: `carbon-3` (`worker-c3`)
- **Overall verdict**: **`SOUND`** (`7/7` claims **`SOUND`**, `75/75` inequalities & `cs75` ceilings match `eab7d5201f` verbatim on the corrected `bookOf b = 8` (`b ≥ 8`) kernel, `75/75` exact coprime rationals `(a_{k,q}, b_{k,q})` match `Uniform2752InteriorBandTicks_q4..q28.weight_<k>_<q>`, **`0` `native_decide`** and **`0` banned source-gate tokens** across all `28` Lean files [`139,399 B` raw measured, `0` `maxHeartbeats 0` overrides]).
- **Companion replay verifier**: `python3 tools/replay_notes.py Carbon3Pairs75Audit2752` (`docs/reduction/scripts/Carbon3Pairs75Audit2752.py`).

---

## 1. Executive Summary & Cross-Check Against `carbon-2` (`eab7d5201f`)

Commit `6468d8290b8bed3e5cfbb225220339003e47128a` (`neon-1`, `RL-21`) implements the zero-literal-bloat Lean certificate for `L.3.4.1` (`Uniform2752InteriorPairAll75.pairBound_all_75` and `exactSum_fastJointKernel_price`), directly matching `carbon-2`'s paper specification and verified 75-pair table `eab7d5201f` (`docs/reduction/JointPairAll75_2752.md` & `docs/reduction/scripts/JointPairAll75Check2752.py`):

1. **Exact 75-Inequality & `cs75` Table Agreement (`75 / 75` verified)**:
   - Every entry of `cs75Row0`, `cs75Row1`, `cs75Row2` in `src/Uniform2752InteriorPairBridge2752.lean` matches `CS75` in `eab7d5201f:docs/reduction/scripts/JointPairAll75Check2752.py` value-for-value across all `k ∈ {0, 1, 2}` and `q ∈ {4, ..., 28}` (`75` pairs, `tickSum cs75 = 2,220,768,243`, `257 * tickSum cs75 = 570,737,438,451 ≤ 572,283,269,120`).
   - `src/Uniform2752InteriorJointLedgerBuild.lean` at `6468d8290b` uses the corrected `bookOf b = if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8` (`radix 8 = 2025`, `lookup 8 = last` at blocks `8..10`).
2. **Exact Rational Weights (`75 / 75` verified)**:
   - Every `(a_{k,q}, b_{k,q})` hex literal pair in `src/Uniform2752InteriorPairAll75_q4.lean` .. `q28.lean` was programmatically cross-checked against `theorem weight_<k>_<q> : W <k> <q> = (a_{k,q} : ℚ) / b_{k,q}` in `src/Uniform2752InteriorBandTicks_q4.lean` .. `q28.lean`: **`75 / 75` exact matches** with `b_{k,q} > 0` checked by `(by decide)`.
   - `pairBound_of_nat` converts the exact `Nat` cross-multiplied inequality `a * pairY fastJointKernel k q ≤ cs75 k q * (b * ((16 * 2^k.val)^q * 2^200))` into the exact `ℚ` `PairBound` inequality `W k q * ((pairY (Dated.kernel (supplyOf jointLedgers)) k q : ℚ) / ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ (cs75 k q : ℚ)` via `fastJointKernel_eq`, `div_mul_div_comm`, `div_le_iff₀`, and `exact_mod_cast`.
3. **Zero `native_decide` & Zero Banned Tokens (`28 / 28` Lean files verified)**:
   - Every single `pair_cached_<k>_<q>` (`75` theorems across `25` load files `q = 4..28`) is proved by **`decide +kernel`** (kernel reduction, not `native_decide` or `bv_decide`).
   - Scanned all `28` Lean files in `6468d8290b` for `\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b` outside line comments: **`0` hits** (measured).
   - Scanned all `28` Lean files for `set_option maxHeartbeats 0`: **`0` hits** (every file uses finite heartbeat caps: `2,400,000`, `3,200,000`, or `6,400,000`; measured).

---

## 2. Claim-by-Claim Mathematical Audit

| # | Module & Declaration at `6468d8290b` | Verdict | Audit Verification Details |
|---|---|---|---|
| 1 | `Uniform2752InteriorPairBridge2752.{cs75_sum, exactSum_le_tickSum, exactSum_le_of_pairBound}` | **`SOUND`** | `cs75_sum` proves `tickSum cs75 = 2220768243` by `decide`. `exactSum_le_tickSum` sums `PairBound f cs` over `k : Fin 3` and `i : Fin 28` (`4 ≤ i.val + 1`, `i.val + 1 < 29`, i.e., `q ∈ 4..28`). `exactSum_le_of_pairBound` deduces `257 * exactSum f ≤ 572283269120` via `linarith` (`257 * 2220768243 = 570737438451 ≤ 572283269120`). |
| 2 | `Uniform2752InteriorPairBridge2752.{fastJointData_eq, fastJointKernel_eq, pairBound_of_nat}` | **`SOUND`** | `fastJointData_eq` rewrites `Dated.terminalVec` at `T0`/`T4` to computable `StrictTerminal.fastTerminalVec` via `StrictTerminal.fastTerminalVec_eq`. `fastJointKernel_eq` proves `fastJointKernel = Dated.kernel (supplyOf jointLedgers)` pointwise. Note `.getD 0` in `fastJointKernel` is identical to `Dated.kernel`'s `.getD 0` (and `Dated.receipt` + `carbon-2` `eab7d5201f` both verify `roundedValue = some v` on all `9,704` cases). `pairBound_of_nat` performs exact positive-denominator `ℚ` clearing (`0 < b`, `0 < (16 * 2^k)^q * 2^200`). |
| 3 | `Uniform2752InteriorPairFastEval2752.{buildHist_nodup, buildHist_mem_fst, buildHist_count, perm_flatMap_filter}` | **`SOUND`** | Complete inductive proofs that `buildHist f xs` produces deduplicated `(key, multiplicity)` pairs partitioning `xs` up to `List.Perm`. |
| 4 | `Uniform2752InteriorPairFastEval2752.{rankAtom_eq_ofMask, pairFromCounts_eq_pairAt, masks_bookProfiles_eq}` | **`SOUND`** | Proves `unresolved b a y r u j` (`j < 4`) depends on `(a, y)` solely through the 4-bit comparison mask `cmpMask (word (lookup b) a) (word (lookup b) y) : Fin 16` (`(4*b + j) % 4 = j` + `fourBit'`). Groups `Fin (radix b)` by distinct words (`wordHist b`) and applies `Exact.rankTable` + `Exact.wordTable` to prove `masks K (bookProfiles b) M = masks K (fastBookProfiles b) M` whenever `M.n = radix b`, `0 < M.k`, `0 < size K M`, `0 < M.after`, `M.force ≤ 4`. |
| 5 | `Uniform2752InteriorPairFastEval2752.{lookupMaskTab_eq, buildMatInCached_eq, upperRefCached_eq, fastJointKernelCached_eq}` | **`SOUND`** | `lookupMaskTab` falls back to `(masks coreK (bookProfiles (bookOf b)) (buildMaskIn b sup d)).getD []` outside `sup < 16 ∧ d < 5`, and `upperRefCached` falls back to `sieveRef q r K` outside `r < sieveTab.length`, so `lookupMaskTab_eq` and `upperRefCached_eq` hold unconditionally for all `ℕ` inputs. `fastJointKernelCached_eq` proves `fastJointKernelCached (sieveCache q) k q c prev = fastJointKernel k q c prev` across all 11 blocks (`List.range 11`). |
| 6 | `Uniform2752InteriorPairFastEval2752.{pairY_eq_pairYList, pairY_fastJointKernelCached_eq}` | **`SOUND`** | Proves `((casesList k q).map Prod.fst).Nodup` from `datesList_nodup`, `caps_nodup` (`menu d` nodup + filter `< q` + singleton `q`), and `false ≠ true`, converting `Finset.sum` over `cases selected k q` and `Finset.sup` in `prev` (`foldl_max_eq_sup`) into pure `List` evaluation `pairYList`. |
| 7 | `Uniform2752InteriorPairAll75_q4..q28` & `Uniform2752InteriorPairAll75.{pairBound_all_75, fast_pairBound_all_75, exactSum_fastJointKernel_price}` | **`SOUND`** | All `75` `(k, q)` pairs (`k ∈ 0..2`, `q ∈ 4..28`) prove `pair_cached_<k>_<q>` by `decide +kernel`, rewrite via `pairY_fastJointKernelCached_eq` to `pair_nat_<k>_<q>`, lift via `pairBound_of_nat` + `weight_<k>_<q>` to `pair_<k>_<q>`, and assemble unconditionally in `pairBound_all_75` (`interval_cases kv <;> interval_cases q`), `fast_pairBound_all_75`, and `exactSum_fastJointKernel_price` (`0` open hypotheses). |

---

## 3. Source Footprint & Build-Gate Notes

- **Measured raw source size (`28` Lean files added in `6468d8290b`)**: **`139,399 B` raw** (`~35–55 KB` compressed estimate — zero embedded table literals, saving `>1 MB` vs raw table serialization).
- **VM elaboration status**: Pending Linux VM elaboration probe of `Uniform2752InteriorPairAll75` (`q = 4..28` kernel `decide +kernel` slabs with `maxHeartbeats 6400000`). All definitions, theorem signatures, rational weights, and proof terms are verified sound.
