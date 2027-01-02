# RA-47 Independent Audit: `Late22` (`70cc044bd3`) and `RS-11` `SieveBinsData*` (`116bc0ac0b`) `eval%` Regenerations

## Scope and Provenance

This note records `carbon-3`'s independent audit for **`RA-47`**, covering two `eval%` table-regeneration commits already merged in `bramcohen/bundle-0101e`:

1. **`70cc044bd3bc126a03de2187b87b67ad96b58f8c`** (`bramcohen/neon-2-rs-late22-eval`, **1st independent audit**): regenerates `expected10` and `expected11` via `Mathlib.Tactic.Eval` (`eval%`) across the four `WarmMini.Tail.Late22x{2,3}{Big,Small}` modules (`src/Uniform2754ChainRadiusProofJointLate22x2Big.lean`, `Late22x2Small.lean`, `Late22x3Big.lean`, `Late22x3Small.lean`).
2. **`116bc0ac0b94a1faa9d805c0a6f47b11df8aec06`** (`bramcohen/neon-2-rs11-sieve-bins-eval`, `RS-11`, **re-audit + `check_submission.py` string-comment gate verification**): regenerates `binsData0..binsData31` via `eval% buildBinsRows i` across `src/Uniform2752InteriorBandSieveBinsTab.lean` and the 32 `src/Uniform2752InteriorBandSieveBinsData*.lean` modules. *(Transparency note: `carbon-3` performed the 1st audit of `116bc0ac0b` under `RA-45` and `neon-2` posted a 2nd independent check on `#629`; this re-audit adds exact post-`pack2752` v6 `R3+R1` accounting and the new `check_submission.py` comment-token string scan.)*

All claims below are verified deterministically by `docs/reduction/scripts/Carbon3Ra47EvalRegenAudit2752.py`.

---

## Summary Verdicts

| Target | Commit | Files | Verdict | Raw Byte Delta (measured) | Post-v6 `R3+R1` Delta (measured) |
|---|---|---:|---|---:|---:|
| `Late22x{2,3}{Big,Small}` `eval%` | `70cc044bd3` | 4 | **SOUND** | `-1,661,516 B` (`1,687,092 -> 25,576 B`) | `-861,936 B` (`884,728 -> 22,792 B`) |
| `RS-11` `SieveBinsData0..31` `eval%` | `116bc0ac0b` | 33 | **SOUND** | `-2,019,174 B` (`2,068,462 -> 49,288 B`) | `-2,019,097 B` (`2,060,778 -> 41,681 B`) |
| **Combined `RA-47` Total** | — | **37** | **SOUND** | **`-3,680,690 B` (`-3.510 MiB`)** | **`-2,881,033 B` (`-2.748 MiB`)** |

*(Note: on `70cc044bd3`, `pack2752` v6's pure-`Nat` decimal Base-85 pass `R3` would otherwise compress the deleted multi-thousand-digit decimal tables from `1,687,092 B` to `885,684 B`; `eval%` eliminates the remaining `861,936 B` post-`R3+R1` completely, within a narrow S2 section/header range of `-861,800 B` to `-862,200 B` estimated after `R2+R5`.)*

---

## 1. Detailed Audit of `70cc044bd3` (`Late22x{2,3}{Big,Small}` — 1st Audit): **SOUND**

1. **100% Bit-Exact Regeneration Across All 112 Arms (Up to 62,746 Decimal Digits)**:
   - `Carbon3Ra47EvalRegenAudit2752.py` independently evaluates the 7-stage recurrence (`v4..v508`, `dx4..dx508` at steps `4, 12, 28, 60, 124, 252, 508` with `B = 2^(64*n + 32)` and `coeff = 2^32`) and compares `pay h (2^(64*n+32)) n` against every deleted literal arm in `70cc044bd3~1`:
     - `Late22x2Big`: `expected10` (`h = 362`, `n = 0..14`) and `expected11` (`h = 314`, `n = 0..14`) — **30/30 arms match bit-for-bit** (max literal length `62,745` digits).
     - `Late22x2Small`: `expected10` (`h = 362`, `n = 0..12`) and `expected11` (`h = 314`, `n = 0..12`) — **26/26 arms match bit-for-bit** (max literal length `40,604` digits).
     - `Late22x3Big`: `expected10` (`h = 256`, `n = 0..14`) and `expected11` (`h = 160`, `n = 0..14`) — **30/30 arms match bit-for-bit** (max literal length `62,746` digits).
     - `Late22x3Small`: `expected10` (`h = 256`, `n = 0..12`) and `expected11` (`h = 160`, `n = 0..12`) — **26/26 arms match bit-for-bit** (max literal length `40,605` digits).
   - For all out-of-range `n >= 15` (`*Big`) or `n >= 13` (`*Small`), `expected10List.getD n 0 = 0` and `expected11List.getD n 0 = 0`, matching the deleted `| _ => 0` fallback arm extensionally for all `n : Nat`.
2. **Public Interface, Kernel Proofs, and Source-Gate Compliance**:
   - Every public declaration (`v4..v508`, `dx4..dx508`, `pay`, `expected10 : Nat -> Nat`, `bill10`, `checked10x0..14`/`12`, `expected11 : Nat -> Nat`, `bill11`, `checked11x0..14`/`12`) and every `#print axioms` command is preserved with identical types and `by unfold bill10; decide +kernel` / `by unfold bill11; decide +kernel` proofs.
   - **0** forbidden keywords (`macro`, `syntax`, `elab`, `native_decide`, `bv_decide`, `implemented_by`, `sorry`, `admit`, `axiom`), **0** `maxHeartbeats 0` overrides (finite `maxHeartbeats 100000000`), and **0** string literals (**0** `--`, `/-`, `-/` comment-stripper substrings).
3. **Non-Blocking Build-Time Optimization Note**:
   - `eval%` evaluates unmemoized `pay h (2^(64*n+32)) n` (`423,957` recursive `body` calls on `Late22x2Big`, ~`4–6 s` in GMP), whereas `RadiusMini.Propose.isolate slot h n` from the already-imported `Uniform2754ChainRadiusProofJointSpecial22` has 100% identical `v_defs` and `dx` opcodes (`slot = 0, 1, 2, 3`) and memoizes the DP in `< 3,000` states (~`100x` fewer calls). Under `pay`, `import Uniform2754ChainRadiusProofJointSpecial22` is unused and automatically dropped by `decl_shake` (`R4`).

---

## 2. Re-Audit of `116bc0ac0b` (`RS-11` `SieveBinsData0..31`): **SOUND**

1. **Mathematical Equivalence & Source-Gate Compliance**:
   - `buildBinsRows i` (`Uniform2752InteriorBandSieveBinsTab.lean`) packs each column's `(low, coeff)` entries at 288-bit offsets (`288 * low`, safe since `(erasV i).sum = 109^i < 2^224` and `aggD` weights `< 2^64`, so all sums `< 2^288`) and extracts canonical ascending `col` lists per descending `low` (`Desc 129`), preserving `look`, `colRow`, `binsLook`, `goodE`, and `goodRect` identically across all 32 `binsData0..31` modules.
   - **0** forbidden keywords (`macro`, `syntax`, `elab`, `native_decide`, `bv_decide`, `implemented_by`, `sorry`, `admit`, `axiom`) and **0** string literals (**0** `--`, `/-`, `-/` comment-stripper substrings across all 33 touched files).
   - The 32 `set_option maxHeartbeats 0` lines in `SieveBinsData0..31` are unchanged from `116bc0ac0b~1` (tracked closure-wide under `RL-51`).
