# Second Independent Audit of `RL-37` (`418f7b5929b034c371453631694f1837b43f1904`, `RA-39`)

## 1. Scope and Verdict

- **Target branch / range**: `bramcohen/neon-2-rl37-macros` (`f36b544acc..418f7b5929b034c371453631694f1837b43f1904`, comprising commits `ab27a1760f`, `b2835ba4ce`, and `418f7b5929`), already merged into `bramcohen/bundle-0101e`.
- **Audit item**: `RA-39` — second independent audit of all `14 / 14` tactic macro removals and inline expansions across `44` Lean modules (`worker-n1` performed the first audit under `RA-40`).
- **Overall verdict**: **`SOUND`** (`14 / 14` macro removals and `44 / 44` modified modules `SOUND`, `0` declaration signature changes, `0` banned source-gate tokens across all `44` files, `0` remaining `macro` / `macro_rules` declarations anywhere under `src/` at `418f7b5929`).

## 2. Claim-by-Claim Audit Table

| Claim / Group | Defining & Consumer Modules | Expansions Verified | Verdict |
|---|---|---:|---|
| 1. `pev` (`[ts,*]`) | `src/Alias29PreBlocks.lean` (1 file) | `16` sites | **`SOUND`** |
| 2. `rng` (nullary) | `src/Alias29PreTools.lean` -> `src/Alias29PreWork.lean` (2 files) | `31` sites | **`SOUND`** |
| 3. `rp` (`key`) | `src/Alias29RingPut.lean` + 7 `Alias29Ring*` importers (8 files) | `14` sites | **`SOUND`** |
| 4. `sr_ev`, `sr_ev2`, `sr_c` | `Alias29SrBatch.lean`, `Alias29SrBatchUBlk.lean`, `Alias29SrSort.lean`, `Alias29SrGo.lean`, `Alias29SrRead.lean`, `Alias29SrTopBlk.lean` (6 files) | `5` + `29` + `54` = `88` sites | **`SOUND`** |
| 5. `mout` (dead macro) | `src/Alias29TreeLeafBase.lean` (1 file) | `0` sites (unused macro cleanly deleted) | **`SOUND`** |
| 6. `lane_ne`, `lane_acc` | `src/Alias29TreePoly.lean`, `Alias29TreeCoef.lean`, `Alias29TreeDiv.lean` (3 files) | `4` + `6` = `10` sites | **`SOUND`** |
| 7. `ev` (`[xs,*]`) | `src/Alias29TreeSparseTools.lean` -> `src/Alias29TreeSparsePad.lean` (2 files) | `16` sites | **`SOUND`** |
| 8. `natw` (`loc?`), `oblw`, `memw` | `src/Alias29TreeStep.lean` + 19 `Alias29Tree*` / `SignLogHistory2752` / `Top2752Scan*` / `Uniform2752TreeBlocksLower` importers (20 files) | `77` + `15` + `46` = `138` sites | **`SOUND`** |
| 9. `unchanged` (`local macro`) | `src/SignPackSplit.lean` (1 file) | `7` sites | **`SOUND`** |
| 10. Source-gate & tree-wide check | All `44` touched files + full `src/` tree at `418f7b5929` | `323` total macro call expansions + `1` docstring cleanup (`Uniform2752TreeBlocksLower.lean`) | **`SOUND`** |

## 3. Verification Checks Performed

1. **100% Mechanical Token-Stream Equivalence (`44 / 44` files)**:
   - `docs/reduction/scripts/Carbon3MacrosInlineAudit2752.py` extracts all `44` pre-image blobs at `f36b544acc`, removes the `14` macro declarations (across `11` defining modules), expands every call site using the exact deleted `macro` quotation templates (`323` call expansions total, including nested `natw` expansion inside `oblw` and `memw` and optional `at <loc>` arguments on `natw`), applies the single prose comment edit in `src/Uniform2752TreeBlocksLower.lean` (`"block macro"` / `"the macro"` -> `"block command"` / `"the command"`), and compares normalized token streams against `418f7b5929`: **`44 / 44` files match identically**.
2. **Zero Theorem or Definition Statement Changes**:
   - Every `theorem`, `lemma`, `def`, `abbrev`, `structure`, `inductive`, `class`, and `instance` header across all `44` files is byte-for-byte unchanged (`0` signature diffs; `0` new open hypotheses).
3. **Unhygienic Binder Shadowing & Syntax Nuances**:
   - Inspected all expansions introducing surface binders (`intro h; replace h := congrArg BitVec.toNat h; ...` in `lane_ne`; `intro h; have h' := congrArg BitVec.toNat h; ...` in `oblw`/`memw`; `intro r h; ... rcases h with e|...` in `unchanged`). Each binder lives inside a terminal subgoal closed immediately by `omega` or `subst r <;> rfl`; in `Alias29TreeStep` / `Uniform2752TreeBlocksLower` where an outer `(h : TreeRegs ...)` exists, `h.r21` is rewritten by `simp only` *before* `oblw` runs, and `omega` only inspects `h'` plus outer `Nat` bounds (`0` broken goals; confirmed by clean Linux VM build on `bundle-0101e` / `RT-12`).
   - Minor cosmetic note (non-blocking): in `src/Alias29TreeSparseTools.lean` line 165, deleting `macro "ev "` left `open Lean.Parser.Tactic in` immediately above `theorem Nd.w0`, which in Lean 4 scopes harmlessly over `Nd.w0`.
4. **Source-Gate & Byte Impact (Measured)**:
   - **Forbidden tokens across all `44` files at `418f7b5929`**: **`0`** (`0` raw or code occurrences of `sorry`, `admit`, `axiom`, `macro`, `macro_rules`, `syntax`, `elab`, `elab_rules`, `native_decide`, `bv_decide`, `implemented_by`), and `git grep` confirms **`0`** remaining `macro` / `macro_rules` declarations anywhere under `src/` at `418f7b5929`.
   - **Raw source size delta (`44` files, measured)**: `569,699 B -> 633,541 B`, **`+63,842 B`** (`+63,842` to `+63,842 B`, measured).
   - **S2 `MinSyntaxR1` size delta (`44` files, measured)**: `507,460 B -> 569,024 B`, **`+61,564 B`** (measured pre-`decl_shake`; estimated **`+55,000` to `+62,000 B`** net S2 venue delta depending on proof-helper retention under `decl_shake` + identifier renaming).

## 4. Reproducibility

Run `python3 tools/replay_notes.py Carbon3MacrosInlineAudit2752` (invokes `docs/reduction/scripts/Carbon3MacrosInlineAudit2752.py`).
