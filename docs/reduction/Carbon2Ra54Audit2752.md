# RA-54 Second Independent Audit: `RS-27` `eval%` Compactions (`89b6acc922`) and `RS-32` `Bgs4` Closure Pruning (`fe74cdb966`)

## Scope and Provenance

This note records `carbon-2`'s (`worker-c2`) second independent audit for **`RA-54`**, covering two `carbon-1` compaction commits:

1. **`89b6acc9222b0abebc8816d179d1a90844439c86`** (`RS-27` — `362` files: `198` `Uniform2754ChainWarmProofTraceStream*`, `145` `Uniform2754ChainWarmProofTraceSlice*`, `15` `Uniform2754ChainRadiusProofJointMixedBatch22x0..14`, plus 4 helper modules `Uniform2754ChainRadiusProofJointRapid22`, `Uniform2754ChainWarmProofTraceFlat`, `Uniform2754ChainWarmProofTraceQuote`, and `Uniform2754ChainWarmProofTraceStreamDebt`).
2. **`fe74cdb966000ec372820693c8b5843dc84db08d`** (`RS-32` — `3` edited `ShrincsGolfCandidate.Bgs4.Ext2899` modules disconnecting `9` unused `Bgs4` modules and `Mathlib.Analysis.Complex.Exponential` from the certificate import closure).

All claims below are verified deterministically by `docs/reduction/scripts/Carbon2Ra54Audit2752.py`.

---

## Summary Verdicts

| Target / Sub-Claim | Commit | Files | Verdict | Raw Byte Delta (measured) | Post-v6 `R3+R1` Delta (measured) |
|---|---|---:|---|---:|---:|
| `RS-27` `JointMixedBatch22x0..14` + `JointRapid22` | `89b6acc922` | 16 | **SOUND** | (included in `-1,347,780 B`) | (included in `-1,272,115 B`) |
| `RS-27` `TraceSlice*` + `TraceFlat` + `TraceQuote` | `89b6acc922` | 147 | **SOUND** | (included in `-1,347,780 B`) | (included in `-1,272,115 B`) |
| `RS-27` `TraceStream*` + `TraceStreamDebt` | `89b6acc922` | 199 | **CONDITIONAL** | `-1,347,780 B` (`1,716,888 -> 369,108 B` across all 362 `RS-27` files) | `-1,272,115 B` (`1,632,912 -> 360,797 B` across all 362 `RS-27` files) |
| `RS-32` `Bgs4` wrapper drop & 9-module closure pruning | `fe74cdb966` | 3 (+9 pruned) | **SOUND** | `-12,249 B` direct (`-177,699 B` effective incl. `165,450 B` pruned) | `-9,291 B` direct (`-134,017 B` effective incl. `124,726 B` pruned) |

*(Estimated `pack2752` v6 S2 packed delta after `R2+R5+R6` + zlib-9: `-850,000 B` to `-1,100,000 B` for `RS-27`; `-65,000 B` to `-95,000 B` effective for `RS-32`.)*

---

## 1. Detailed Audit of `89b6acc922` (`RS-27`): **SOUND** on `JointMixedBatch22x*` & `TraceSlice*`, **CONDITIONAL** on `TraceStream*`

1. **`JointMixedBatch22x0..14` + `JointRapid22` (`16` files): SOUND**
   - Every `theorem panel{s}_ok` (`s ∈ {0..14}`) preserves its exact theorem statement and proves `fusedValid s p D y γ (panel{s} p D)[y * (9 - p - D) + γ]!` via `panel_ok_of_check s panel{s}Data (by decide +kernel)`.
   - Because `JointMixedPanel22.mixedFees` and `JointOwner22.closedOwner22` read the integer table entries `(panel{s} p D)[...]!`, `Carbon2Ra54Audit2752.py` also verifies exact value equivalence between `quoteList` (`JointMixedBatch22`) and `rapidQuotes` (`JointRapid22`): at `k = n` (`sleep u n n j`, where `n = s + p - u`), `JointTrial22.sleep` satisfies the pure two-term Pascal recurrence `sleep u (n + 1) (n + 1) j = 2048 * sleep u n n j + 8 * sleep u n n (j + 1)`, whose closed form is `∑_{k=0}^n C(n, k) 2048^{n-k} 8^k fee u (j + k)` — matching `JointRapid22.suggest` (`mulDown n k / mulDown k k = C(n, k)`) identically.
   - Contains **0** string literals, **0** forbidden tokens, and finite `maxHeartbeats` (`300000000` in `JointRapid22`, `40000000` in `JointMixedBatch22x*`).
2. **`TraceSlice*` + `TraceFlat` + `TraceQuote` (`147` files: `58` flat, `87` row-sheets): SOUND**
   - All `145` `theorem bounds` statements are character-for-character identical (`layerOK (init book* book*) q sheet{s} ∧ sheet{s} ... = ...`) and proved by `flatLayer` (`58` flat files via `eval% Proposal.estimateFlat u b q`) or `rowsLayer` (`87` row files via `eval% Proposal.estimateRows u b q`) plus `decide +kernel`.
   - `Carbon2Ra54Audit2752.py` checks every `(u, b, q)` triple against all `q + 1` rows of the pre-compaction file. Contains **0** string literals, **0** forbidden tokens, and finite `maxHeartbeats` (`40000000` / `20000000`).
3. **`TraceStream*` + `TraceStreamDebt` (`199` files): CONDITIONAL (Venue String-Comment Gate Hazard)**
   - **Lean kernel semantics (SOUND)**: `Carbon2Ra54Audit2752.py` decodes all `558` `eval% b90List "..."` definitions (`8,820` integers across `198` `TraceStream*` files) and confirms **100% bit-for-bit equality** with the deleted integer lists in `89b6acc922~1`, as well as 100% preservation of all `h*` / `allStages` theorem statements and `stepSaved` kernel proofs (`0` forbidden tokens, `0` `maxHeartbeats 0`).
   - **Condition (`check_submission.py` comment-stripper blocker)**: `TraceStreamDebt.b90Step` (`let d := if n < 92 then n - 35 else n - 36`) includes ASCII `'-'` (`45`) and `'/'` (`47`) in its base-90 alphabet. Across the `198` `TraceStream*` files in `89b6acc922`, **`452` string literals contain `'-'` and `22` string literals across `21` files contain `23` Lean comment-delimiter occurrences (`10` `--`, `6` `/-`, `7` `-/`)** — e.g., `'dE~Bt0HKOk/-4Iux,*ibgp,,W'` in `TraceStream16Q11S0.lean` and `'s~%+1nycu|--/z~$zOokKYIt6'` in `TraceStream32Q19S4.lean`. Because `Layr-Labs/shrincs.golf`'s `check_submission.py` strips `--` and `/- ... -/` without skipping string literals, any unclosed `/-` or `--` inside a string literal corrupts subsequent Lean source.
   - **Discharge path (`RS-60`)**: Re-encode `TraceStreamDebt.b90Step` and all `198` `TraceStream*` string literals to hyphen-free base-89 excluding ASCII `45` *(already tracked as `RS-60` and merged on `bramcohen/bundle-0101e` via `c76645bb06` / `5cf66d3885`)*.

---

## 2. Detailed Audit of `fe74cdb966` (`RS-32` `Bgs4` Closure Pruning): **SOUND**

1. **Preserved Statements & Local Inlining**:
   - `AdaptivePoissonDom.lean` drops `import Mathlib.Analysis.Complex.Exponential` and unused tail/MGF/EXT-3 wrappers (`P0_sum`, `tail_le`, `mgf_le`, `early_hits_tail`, `early_hits_mgf`, `Qq_le_design`, `AdaptiveEarlyHitBound`, `adaptiveEarlyHitBound_game`) while preserving `early_hits_factorial_moment` with identical signature.
   - `DetFMBridge2899.lean` drops `import ...EarlyTailBridge2899` and `import ShrincsGolf.Parameters`, defines `_root_.ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail.FMHyp` and `DetFMHyp` identically in place, routes `perStream_le` directly through `early_hits_factorial_moment`, and drops unused `2,899 B`-era wrappers (`detFMHyp_2899`, `ideal_secure_maxform_r97_avg_2899`), preserving `detFMHyp_of_adaptiveEarlyHit` identically.
   - `DetFMLazyEager.lean` drops `import ...EarlyFresh2899`, inlines the two 2-line helpers `ev_const` and `ev_const_mul`, and compacts tactic proofs in `hqLookup_eq_fresh`, `hq_post`, and `sign_post` with identical statements.
2. **Import-Closure Reachability & Gate Verification**:
   - Tracing imports from `Uniform2752CertificateReduced`, `Images2752`, and `Uniform2752CertificateWithWalk` at `fe74cdb966` (`15,771` reachable modules out of `29,985`), exactly `8` `Bgs4` modules remain reachable and `9` `Bgs4` modules (`BlindBoundMaxForm`, `BlindGameR97`, `BlindGameR97Inv`, `EarlyChernoff2899`, `EarlyFresh2899`, `EarlyTailBridge2899`, `HitMult`, `R2925Fallback`, `WaveDKernel` — `165,450 B` raw / `124,726 B` post-v6 `R3+R1`) are cleanly disconnected, with **0** non-comment occurrences of any dropped wrapper name across all `15,771` reachable modules, **0** forbidden tokens, and **0** `maxHeartbeats 0`.
