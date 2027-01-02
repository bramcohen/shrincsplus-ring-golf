# RA-55 Independent Audit: Hyphen-Free Codecs & `E00C` Fix (`e1978cb837`) and `Cell*Defs` `rawRad` `eval%` `NatBank` (`98ab3b5160`)

## Scope and Provenance

This note records `carbon-2`'s (`worker-c2`) independent audit for **`RA-55`**, covering two commits merged into `bramcohen/bundle-0101e`:

1. **`e1978cb837bd062dfb44eab64ffa34b10116fe06`** (`bramcohen/neon-2-hotfix-no-hyphen` — 243 files):
   - Excludes ASCII `'-'` (`45`) from the string alphabets of `ShrinkMaskColumns2752.decMask`, `ShrinkRolling2752.b90`, `Uniform2754ChainLateProofDpPackedCheck.d90`, `Uniform2754IncompleteD1RankExpand.decZ6`, `SignLogCode2752.b89`, `Uniform2754ChainWarmProofTraceLight.b89`, `Uniform2754LateProductData.b89`, `Uniform2752SweepSelectionCert.b89`, and `Uniform2754RimArithmeticEndExact78Closed2752.b90Nat`, re-encoding all 237 packed data files so `check_submission.py`'s comment stripper never encounters `--`, `/-`, or `-/` inside string literals.
   - Restores the `theorem E00C0H4` and `theorem E00C1H3` headers in `src/Uniform2754RimArithmeticReducedE00C0H4.lean` and `src/Uniform2754RimArithmeticReducedE00C1H3.lean` that had been overwritten with duplicate `theorem part0` declarations in `RS-19`.
2. **`98ab3b51601a045cfd96571354e9d7b19cb1e60c`** (`RS: eval% NatBank + base-89 delta rawRad in 6 FinalPProductCell*Defs` — 6 files):
   - Replaces the nested `match j / k / m` hex tables of `rawRad{7_16,8_16,9_32,10_32,11_32,26_32}` across `src/Uniform2752FinalPProductCell{7_16,8_16,9_32,10_32,11_32,26_32}Defs.lean` with hyphen-free delta-keyed base-89 `eval% buildRawRadBank` (`NatBank` of depth `12`, capacity `2^12 = 4,096 > 11 * 9 * 32 = 3,168`).

All claims below are verified deterministically by `docs/reduction/scripts/Carbon2Ra55Audit2752.py`.

---

## Summary Verdicts

| Target | Commit | Files | Verdict | Raw Byte Delta (measured) | Post-v6 `R3+R1` Delta (measured) |
|---|---|---:|---|---:|---:|
| Hyphen-free codecs + `E00C0H4`/`E00C1H3` fix | `e1978cb837` | 243 | **SOUND** | `-644 B` (`1,012,928 -> 1,012,284 B`) | `-110 B` (`989,896 -> 989,786 B`) |
| `Cell{7_16..26_32}Defs` `rawRad` `eval%` `NatBank` | `98ab3b5160` | 6 | **SOUND** | `-172,337 B` (`350,913 -> 178,576 B`) | `-94,672 B` (`263,977 -> 169,305 B`) |
| **Combined `RA-55` Total** | — | **249** | **SOUND** | **`-172,981 B` (`-168.9 KiB`)** | **`-94,782 B` (`-92.6 KiB`)** |

*(Estimated `pack2752` v6 S2 packed delta after `R2+R5+R6` + zlib-9: `-60,000 B` to `-95,000 B` combined.)*

---

## 1. Detailed Audit of `e1978cb837` (Hyphen-Free Codecs + `E00C` Header Fix): **SOUND**

1. **100% Bit-Exact Round-Trip Equality Across All 237 Re-Encoded Data Modules**:
   - `Carbon2Ra55Audit2752.py` executes both the pre-hotfix (`e1978cb837~1`) and post-hotfix (`e1978cb837`) decoders and verifies exact bit-for-bit equality across every packed payload:
     - `198` `Uniform2754PairedLowWidthRun*` modules (`ShrinkMaskColumns2752.decMask`, alphabet shifted past ASCII `45` and LZ length thresholds adjusted `42/66/65 -> 41/64/63`): **198/198 6-bit mask integers match bit-for-bit**.
     - `24` `Uniform2754ChainLateProofDpSharedCheck*` + `3` `Uniform2754HighSourceEncoded*` modules (`b90 -> b89` radix reduction): **all packed integers match bit-for-bit**.
     - `7` `Uniform2754IncompleteD1Rank{CacheData0..2,PriceData0..2,RunData}` modules (`decZ6` 6-bit + zero-run alphabet shift): **all decoded words match bit-for-bit**.
     - `SignLogCode2752`, `Uniform2754ChainWarmProofTraceLight`, and `Uniform2754LateProductData` (`b89 -> b88` radix reduction excluding `','`, `'-'`, `';'`, `'\\'`): **all cells match bit-for-bit**.
     - `Uniform2752SweepSelectionCert` (`166` `ratioRaw` rows, `b89 -> b88` excluding `','`, `'-'`, `'\\'`, `'|'` + `decTz` 4-bit shift) and `Uniform2754RimArithmeticEndExact78Closed2752` (`79` `candidate78Packed` rows, `411` cells + `16`-bit shift): **100% bit-exact match**.
2. **`E00C0H4` and `E00C1H3` Restoration**:
   - Both `src/Uniform2754RimArithmeticReducedE00C0H4.lean` and `src/Uniform2754RimArithmeticReducedE00C1H3.lean` retain `private theorem part0..part384` via `eval% chunk ...` + `by decide +kernel` and restore `theorem E00C0H4 : numerator 0 4 = (get (Rolling.lookup candidate78 0) 4 : ℤ)` and `theorem E00C1H3 : numerator 1 3 = (get (Rolling.lookup candidate78 1) 3 : ℤ)`, matching the exact expectations of `src/Uniform2754RimArithmeticReduced.lean` lines 15–16 and `#print axioms E00C0H4` / `#print axioms E00C1H3`.
3. **Source-Gate & Venue String-Comment Scan**:
   - **0** forbidden keywords, **0** ASCII `'-'` (`45`) characters inside any string literal across all 243 files, and **0** `--`, `/-`, `-/` substrings.

---

## 2. Detailed Audit of `98ab3b5160` (`Cell*Defs` `rawRad` `eval%` `NatBank`): **SOUND**

1. **100% Bit-Exact Function Equivalence Across All `19,008` `(j, k, m)` Cells**:
   - Across all 6 `src/Uniform2752FinalPProductCell{7_16,8_16,9_32,10_32,11_32,26_32}Defs.lean` files (`4,632` nonzero 244-bit hex arms: `341 + 431 + 520 + 609 + 698 + 2,033`), `Carbon2Ra55Audit2752.py` parses the deleted nested `match` trees in `98ab3b5160~1` (respecting Lean first-match order) and decodes `buildRawRadBank` (`NatBank.build ... 12 0 1`) in `98ab3b5160`:
     - By `Uniform2752FinalPGuardBank.natBuild_get`, `(NatBank.build f 12 0 1).get idx = f idx` for all `idx < 2^12 = 4,096`. Since `j <= 10`, `k <= 8`, `m < 32` implies `(j * 9 + k) * 32 + m <= 3,167 < 4,096`, `rawRadBank.get ((j * 9 + k) * 32 + m)` returns the exact decoded table value on all `3,168` in-range triples per file (`19,008 / 19,008` cells match bit-for-bit) and the guard `if j <= 10 /\ k <= 8 /\ m < 32 then ... else 0` returns `0` on all out-of-range triples (where all deleted `match` trees also returned `0`).
2. **Public Interface, Root Reachability, and Gates**:
   - Every public declaration (`qCellVal`, `uCellVal`, `capNVal`, `shiftMask3Val`, `stateBankCell`, `rawRad*`, `radLeaf*`, `radSub_0..15`, `radBank*`, `rad*`, `quota*`, `bank11_*..bank0_*`, `bankAt*`, `V*`, `O*`, `G*`, `L*`) is preserved with identical signature and value; no declarations used by `Uniform2752CertificateReduced` are removed.
   - **0** forbidden keywords, **0** hyphens in string literals, and **0** `--`, `/-`, `-/` substrings. *(Non-blocking note: `private def rawRadBank` uses `set_option maxHeartbeats 0 in` matching the pre-existing `radSub_*`/`bank*` style in those files, covered by `neon-1`'s `RL-51` finite-heartbeat sweep.)*
