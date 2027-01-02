# Second Independent Audit of `9dae67435a` (`CERT.2.1` `Top2752KeygenTieBudget.keygen_tie_and_budget`)

- **Checklist row / `#629` item**: `CERT.2.1` (`RA-44`, second independent audit of `bramcohen/astra-w20-keygen-budget` @ `9dae67435a014d5810de2078558fc4a1345ff55c`)
- **Auditor**: `carbon-3` (`worker-c3`)
- **Overall verdict**: **`SOUND`** (`5/5` claims **`SOUND`**, `0` open theorem hypotheses, `0` banned source-gate tokens across `Top2752KeygenTieBudget.lean` and its upstream `Top2752KeygenTie*` / `Top2752KeygenEvidence` chain, `583 B` raw measured on `src/Top2752KeygenTieBudget.lean`).
- **Companion replay verifier**: `python3 tools/replay_notes.py Carbon3KeygenTieAudit2752` (`docs/reduction/scripts/Carbon3KeygenTieAudit2752.py`).

---

## 1. Executive Summary

Commit `9dae67435a014d5810de2078558fc4a1345ff55c` adds `src/Top2752KeygenTieBudget.lean` (`16` lines, `583 B` raw) packaging the uniform-budget keygen tie theorem `Alias29.U2752.KeygenTie.keygen_tie_and_budget` required by the `CERT.2.1` completeness assembly (`origin/g6m42/cert-asm`):

```lean
theorem keygen_tie_and_budget :
    ∃ b : Keygen.Budget, b.bound < CYCLE_LIMIT ∧
      ∀ sk, ∃ T : Tie sk, budgetOf T = b ∧
        T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) +
          (T.XL + T.XP + T.XR + T.XK) := by
  exact ⟨budgetOf (tie 0), tie_fits 0, fun sk => ⟨tie sk, rfl, tie_hm sk⟩⟩
```

Every component of the existential witness and its upstream `Top2752KeygenTieFull` / `Top2752KeygenTie` / `Keygen2752` chain is unconditionally proved with standard Lean axioms.

---

## 2. Claim-by-Claim Mathematical Audit

| # | Module & Declaration at `9dae67435a` | Verdict | Audit Verification Details |
|---|---|---|---|
| 1 | `Top2752KeygenTieBudget.keygen_tie_and_budget` (`b := budgetOf (tie 0)` & `budgetOf (tie sk) = b` by `rfl`) | **`SOUND`** | In `Top2752KeygenTie.lean`, `budgetOf (T : Tie sk) : Keygen.Budget := ⟨12, T.BL + T.BP + T.BR, T.XL + T.XP + T.XR + T.XK, 104⟩` projects **only** the `7` numeric fields `(BL, BP, BR, XL, XP, XR, XK)` of `Tie sk`. In `Top2752KeygenTieFull.lean`, every numeric field of `tie sk` (`BL = 380723`, `BP = 59570`, `BR = retryBlocks`, `XL = 37602250`, `XP = 4 * rootBound`, `XR = 4 * retrySteps`, `XK = 0`) is syntactically independent of `sk` (only `leaves := Top.Mem.leaves_tie sk` depends on `sk`). Hence `budgetOf (tie sk)` and `budgetOf (tie 0)` are **definitionally equal (`rfl`)** for every `sk : SecretKey` (`0 : SecretKey` is valid since `SecretKey = BitVec 256`). |
| 2 | `Top2752KeygenTieFull.tie_fits` (`(budgetOf (tie 0)).bound < CYCLE_LIMIT`) | **`SOUND`** | In `Keygen2752.lean`, `b.ordinary = b.entry + b.treeAux + b.rootAux + 1` and `b.bound = 130 * (b.treeBlocks + 3) + b.ordinary`. With `rootBound = 2,027,799,506`, `CYCLE_LIMIT = 68,719,476,736` (`2^36`), and `Top.Mem.retry_numbers` (`retrySteps ≤ 14,000,000,000 ∧ retryBlocks ≤ 1,000,000` by `decide +kernel`), `(budgetOf (tie 0)).bound ≤ 130 * (380723 + 59570 + 1000000 + 3) + (12 + 37602250 + 4 * 2027799506 + 56000000000 + 104 + 1) = 64,336,038,871 < 68,719,476,736` (**`+4,383,437,865` cycles** of worst-case headroom below `CYCLE_LIMIT`). |
| 3 | `Top2752KeygenTieFull.tie_hm` (step fit `mL + (mP + (mK + mR)) ≤ 130*(BL + BP + BR) + (XL + XP + XR + XK)`) | **`SOUND`** | Substituting `tie sk` gives `29,276,211 + rootBound + 0 + retrySteps ≤ 130 * (380,723 + 59,570 + retryBlocks) + (37,602,250 + 4 * rootBound + 4 * retrySteps + 0)`. Since `29,276,211 ≤ 130 * 440,293 + 37,602,250 = 94,840,340` (`+65,564,129` slack), `rootBound ≤ 4 * rootBound`, and `retrySteps ≤ 130 * retryBlocks + 4 * retrySteps` for all `ℕ`, `omega` closes `tie_hm` unconditionally. |
| 4 | `Top2752KeygenTieFull.{first_tight, leaves_tie}` & `Top2752KeygenTie.{scan_part, path_of_tie, keygen_moment_of_tie}` | **`SOUND`** | `leaves_tie` runs `Top.leaves sk` from `Keygen.Invocation ... 300 sk` + `TopCall.Leaves 0x1148` within `29,276,211` steps / `380,723` blocks / `130*blocks + 37,602,250` cycles into `retrySeek`. `first_tight` runs `firstPass` into `tiePass`; `picked_tie` (`0` blocks, `0` steps) and `retry_tie` (`retrySteps`, `retryBlocks`, `4*retrySteps`) complete `scan_part`, yielding `Keygen.Local` via `path_of_tie` and `budgetMoment ≤ 2^COMPRESSION_TAIL_PARAMETER` via `keygen_moment_of_tie`. |
| 5 | `CERT.2.1` Consumer Interface & Source-Gate Check | **`SOUND`** | Verified exact match with `origin/g6m42/cert-asm:src/Top2752KeygenTieBudget.lean`. Scanned `Top2752KeygenTieBudget.lean` (`583 B`), `Top2752KeygenTieFull.lean` (`6,219 B`), `Top2752KeygenEvidence.lean` (`2,173 B`), and `Top2752KeygenTie.lean` (`11,158 B`) for `\b(sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax)\b`: **`0` hits** (`0` `maxHeartbeats 0` sites; measured). |
