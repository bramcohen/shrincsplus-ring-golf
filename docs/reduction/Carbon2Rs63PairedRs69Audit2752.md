# Independent Audit of `4100cddedc` (`RS-63` `SmallV*`), `c8706823ba` (`PairedLowWidthRun*`), and `341fc4d831` (`RS-69` `ScaleAdaptiveCompact*`)

## Scope and Provenance

This note records `carbon-2`'s (`worker-c2`) independent audit of three compaction commits:

1. **`4100cddedc6195522e2f23fc8ba02bd13a14d286`** (`neon-3` `RS-63` — `29` files: `src/ShrinkSmallSeries2752.lean` + `28` `src/Uniform2754SmallV{1..28}.lean` modules).
2. **`c8706823baa3268cb9f784651ff48a3dcf948cbb`** (`neon-2` `PairedLowWidthRun` second pass — `199` files: `src/ShrinkMaskCut2752.lean` + `198` `src/Uniform2754PairedLowWidthRun*Closed2752.lean` modules).
3. **`341fc4d83197ae5a56fe1a76d7ecdf371539b154`** (`neon-2` `RS-69` — `9` `src/Uniform2754RimArithmeticScaleAdaptiveCompact{500,501,502,503,511,512,513,523,900}.lean` modules).

All claims below are verified deterministically by `docs/reduction/scripts/Carbon2Rs63PairedRs69Audit2752.py`.

---

## Summary Verdicts

| Target | Commit | Files | Verdict | Raw Byte Delta (measured) | Pre-R4 `R3+R1` Delta (measured) | Post-R4 (`decl_shake`) Delta |
|---|---|---:|---|---:|---:|---:|
| `RS-63` `SmallV{1..28}` (`buildSmallWords` + `valOfList` + `verifiedOf`) | `4100cddedc` | 29 | **SOUND** | `-51,952 B` (`96,591 -> 44,639 B`) | `-49,090 B` (`83,526 -> 34,436 B`) | `~-49,090 B` (all 28 live) |
| `PairedLowWidthRun*Closed2752` (`MaskColumns` `F P M`) | `c8706823ba` | 199 | **SOUND** | `-99,729 B` (`433,800 -> 334,071 B`) | `-97,673 B` (`422,951 -> 325,278 B`) | `~-97,673 B` (all 198 live) |
| `RS-69` `ScaleAdaptiveCompact*` (`rTree` & `right*` removal) | `341fc4d831` | 9 | **SOUND** | `-121,771 B` (`145,660 -> 23,889 B`) | `-116,307 B` (`139,353 -> 23,046 B`) | **`0 B`** (`decl_shake` already drops unused defs) |

*(Estimated `pack2752` v6 S2 packed delta after `R4+R3+R1+R2+R5+R6` + zlib-9: `-30,000 B` to `-45,000 B` for `4100cddedc`; `-55,000 B` to `-80,000 B` for `c8706823ba`; `0 B` packed for `341fc4d831`, though `341fc4d831` removes 9 `eval% buildRTree claims` elaborations during full-repo `lake build`.)*

---

## 1. `4100cddedc` (`RS-63` `Uniform2754SmallV{1..28}`): **SOUND**

1. **100% Bit-Exact Value Round-Trip Across All `616` `(u, b)` Entries**:
   - Across all `28` `Uniform2754SmallV{1..28}.lean` modules, `Carbon2Rs63PairedRs69Audit2752.py` evaluates every shifted seed `0x... <<< s` in `buildSmallWords n (...)` and confirms **100% bit-for-bit equality** with the pre-compaction `t16_11` literal.
   - `buildSmallWords n t11` executes the exact 21-step `deriveWord` DAG (`t16_10..t16_5`, then `{t16,t32,t64}_{4..0}`) and emits `[t16_0..t11, t32_0..t32_4, t64_0..t64_4]` via `FastList.listNatToExpr` (`mkRawNatLit`), and `valOfList ws` indexes `[0..11]`, `[12..16]`, and `[17..21]` with `0` fallback elsewhere — matching the deleted 22-arm `val` function on every `(u, b) ∈ ℕ × ℕ`.
2. **Preserved Public Statements & Gates**:
   - `val`, `v`, and `theorem verified (u b : ℕ) (hu : u=16 ∨ u=32 ∨ u=64) (hb : b<11) : test low n v u b = true` are unchanged in all 28 modules, and **0** external modules in the certificate closure reference the folded `pass0..pass3` lemmas.
   - **0** string literals, **0** forbidden tokens, and finite `maxHeartbeats 120000000`.

---

## 2. `c8706823ba` (`PairedLowWidthRun*Closed2752` Second Pass): **SOUND**

1. **100% Unchanged Values and Public Theorem Statements (`1,044` Theorems)**:
   - Every `def` and `abbrev` (`raw`, `mask`, `offers`, `enormous`, `result`) and every `decMask` string literal across all `198` `Uniform2754PairedLowWidthRun*Closed2752.lean` files is character-for-character identical (**0** hyphens, **0** `--`/`/-`/`-/` comment tokens).
   - Every public theorem statement — `198` `digits`, `192` `broadOK`, and `654` `part*` (`1,044` public theorems total) — is preserved identically. All `private theorem f* : F mask raw lo n` slice chains partition `[0, 9)` contiguously without gaps, and **0** external modules in the certificate closure reference `wideFits` or `fits0..fits8`.
   - **0** forbidden tokens and finite `maxHeartbeats 250000000`.

---

## 3. `341fc4d831` (`RS-69` `ScaleAdaptiveCompact*` Dead `rTree`/`right*` Removal): **SOUND**

1. **Exact Line-Subsequence & 100% Certificate-Closure Non-Use Verification**:
   - Across all `9` `Uniform2754RimArithmeticScaleAdaptiveCompact{500,501,502,503,511,512,513,523,900}.lean` files, every post-commit file is an exact line-subsequence of its pre-commit file deleting exclusively `9` `private def rTree` definitions and `2,714` `def right* : Endpoints := rTree.get ...` definitions (`2,723` deleted definitions total; `1,105` distinct identifier names). Every retained `claims`, `lTree`, and `left*` definition is character-identical.
   - Tracing the full import closure of `Uniform2752CertificateReduced`, `Images2752`, and `Uniform2752CertificateWithWalk` at `341fc4d831` (`15,776` reachable modules), **0** modules anywhere in the closure reference `rTree` or any of the `2,714` deleted `right*` definitions.
   - Note on packed byte impact: because `pack2752`'s `R4` (`decl_shake.py`) stage already shakes unreachable declarations before `R3`/`R1`/`R2`, `341fc4d831` yields **`0 B`** additional post-`decl_shake` packed savings (matching `neon-2`'s `#629` withdrawal note), though it Remains **SOUND** and avoids 9 `eval% buildRTree claims` elaborations in unshaken builds.
