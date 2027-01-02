# Independent Round-Trip Audit of `RS-26` (`c3481750ccbf0c2496076c51705184f5300f7730`, `RA-49`)

## 1. Scope and Verdict

- **Target branch / commit**: `bramcohen/neon-2-rs26-incomplete-d1-b90` @ `c3481750ccbf0c2496076c51705184f5300f7730` (building on `RS-14` `4b2f747356`).
- **Audit item**: `RA-49` — independent round-trip and source-gate audit of `decZ6` 6-bit + zero-run-length (`zRLE`) `eval%` regeneration across all `8` touched `Uniform2754IncompleteD1Rank*` modules (`1` helper module + `7` data modules, `9` regenerated `Nat` literals).
- **Overall verdict**: **`SOUND`** (`9 / 9` regenerated literals decode bit-for-bit identically to the deleted `0x...` hex literals, `0` public theorem/definition signature losses or alterations, `0` forbidden source-gate tokens).

## 2. Claim-by-Claim Audit Table

| Module | Regenerated Declaration(s) | Kernel Guard Retained | Round-Trip Match | Verdict |
|---|---|---|---|---|
| `src/Uniform2754IncompleteD1RankExpand.lean` | `def decZ6 (s : String) : ℕ` | Pure `List.foldl` 6-bit + `zRLE` decoder (`d < 64`: `acc + (d <<< shift), shift + 6`; `64 <= d < 90`: `shift + 6 * (d - 62)`) | 90-char ASCII (`35..43`, `45..91`, `93..126`, omitting `"` and `\`) | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankCacheData0.lean` | `cacheData0` | `cacheValid0` (`by decide +kernel`) | Exact bit-for-bit match | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankCacheData1.lean` | `cacheData1` | `cacheValid1` (`by decide +kernel`) | Exact bit-for-bit match | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankCacheData2.lean` | `cacheData2` | `cacheValid2` (`by decide +kernel`) | Exact bit-for-bit match | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankPriceData0.lean` | `amountData0` | `amountValid0` (`by decide +kernel`) | Exact bit-for-bit match | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankPriceData1.lean` | `amountData1` | `amountValid1` (`by decide +kernel`) | Exact bit-for-bit match | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankPriceData2.lean` | `amountData2` | `amountValid2` (`by decide +kernel`) | Exact bit-for-bit match | **`SOUND`** |
| `src/Uniform2754IncompleteD1RankRunData.lean` | `runData0`, `runData1`, `runData2` (`runCount0..2` unchanged) | `runDataEq0..2` (`by decide +kernel`) | Exact bit-for-bit match (`3 / 3`) | **`SOUND`** |

## 3. Byte Savings & Source-Gate Measurements

- **Round-trip bit coverage**: **`9 / 9` definitions** across `7` data modules (`681,876` aggregate bit-length bits verified, **`0` mismatches**).
- **Source-gate check**: **`0`** occurrences of `sorry`, `admit`, `axiom`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `native_decide`, `bv_decide`, or `implemented_by` across all `8` files.
- **Measured byte savings**:
  - **Raw `.lean` source delta (`8` files, measured)**: `221,791 B -> 122,648 B`, **`-99,143 B`** (`99,143 B` saved, measured).
  - **Post-`R3` (`Base85PackR3`) + `R1` (`MinSyntaxR1`) S2 venue byte delta (`8` files, measured)**: `154,201 B -> 118,682 B`, **`-35,519 B`** net incremental S2 venue bytes saved on top of R3 Base-85 hex packing (range **`35,000` to `36,000 B`** net S2 venue bytes saved after R3+R1+R2, measured).

## 4. Reproducibility

Run `python3 tools/replay_notes.py Carbon3Rs26RoundTripAudit2752` (invokes `docs/reduction/scripts/Carbon3Rs26RoundTripAudit2752.py`).
