# RS-64 Compaction Design: `Alias29Sr*` Symbolic-Execution `Result` Literals and `Stp` Relocation Proofs

## Overview & Reachability Baseline

All 15 `Alias29Sr*` symbolic-execution block modules (`Alias29SrSort`, `Alias29SrRead`, `Alias29SrLink`, `Alias29SrCall`, `Alias29SrHash`, `Alias29SrChain`, `Alias29SrBatch`, `Alias29SrBatchMark`, `Alias29SrBatchUBlk`, `Alias29SrTopBlk`, `Alias29SrGo`, `Alias29SrLazyHash`, `Alias29SrLazyBlk`, `Alias29SrLazyPut`, `Alias29SrLazyEnd`) are **100% reachable** from `Uniform2752CertificateReduced` and `Images2752` on `bramcohen/bundle-0101e @ 3aec207f04320cdbc89ee542c99b8b9e7aa2ac08`.

Moreover, within the `Alias29Sr*` import DAG, `Alias29SrSort` is the **single common ancestor** of all 14 other modules (`Alias29SrSort -> Alias29SrMerge -> Alias29SrTwins -> Alias29SrSpec -> ...`), and every single one of the 15 modules resides in `namespace Alias29.Images.FieldTree.Sr` (or sub-namespaces `.Top` / `.Z`) with **zero `noncomputable` sections**.

| Scope (`15` reachable `Alias29Sr*` modules) | Before | After | Delta | Status |
|---|---:|---:|---:|---|
| Raw Lean source bytes | `434,193 B` | `357,081 B` | **`-77,112 B`** (`-75.3 KiB`) | **measured** (`Carbon3Rs64Compaction2752.py`) |
| Post-`MinSyntaxR1` (`R1`, `pack2752` v6 `8563cb19bc`) | `381,977 B` | `308,368 B` | **`-73,609 B`** (`-71.9 KiB`; `-72,645 B` under v9 `R1`) | **measured** (`Carbon3Rs64Compaction2752.py`) |
| Post-`R2..R5b` packed S2 venue bytes | — | — | **`-68,000 B` to `-73,000 B`** (`-66.4` to `-71.3 KiB`) | **estimated** (will be measured directly with `pack2752` v9) |
| Public theorem statement / `μG` cost delta | — | — | **`0` changes / `0 μG`** | `0` new files, `0` forbidden tokens, `0` strings |

---

## 1. Bottleneck Diagnosis

1. **163 Materialized `Result` AST Literals (`69,631 B` raw)**:
   - Across the 15 files, `163` block witnesses emit full `ShrincsGolfCandidate.M167_2832.Machine.Rv.Result` syntax trees (`RegFile.init with r2 := ..., r5 := ...`, `SymMem` lists, `Oblig.valid` / `Oblig.ne` lists), immediately followed by `theorem <name> : symRun <cfg> <code> 0x1000#64 <fuel> = some <name>.res := by rfl`.
   - Meanwhile, `src/Alias29Rv.lean` (lines 85–762) **already derives and exports `Lean.ToExpr` for `Result` and every constituent type** (`Reg`, `WordOp`, `LoadKind`, `StoreKind`, `BinOp`, `UnOp`, `CmpOp`, `E`, `Addr`, `Oblig`, `RegFile`, `SymState`, `Stop`, `Result`).
2. **122 Boilerplate `Stp` Relocation Proofs (`51,414+ B` raw) + 264 `(by decide)` Shift Rewrites**:
   - Every straight-line, jump, and branch `Stp` theorem repeats `symRun_reloc <thm> rfl (CodeAt.sub hc i n (by decide)) s hpc ...`, `SymState.regsPreserved rfl s _`, `SymState.memEq_of_nil rfl s _`, and a second line `rw [SymState.toState_pc]; dsimp only [<thm>.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl` (or `pcT` / `pcF` with `first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _`).
   - Post-`RL-37` macro inlining also duplicated `evL _ 16 (by decide), evL _ 32 (by decide), ...` (`264` `(by decide)` calls) inside `simp only [...]` blocks.

---

## 2. Zero-Statement-Change Compaction Mechanism

All shared helpers are placed directly inside `src/Alias29SrSort.lean` (`namespace Alias29.Images.FieldTree.Sr`, `0` new files, `0` edits outside `src/Alias29Sr*.lean`):

1. **Compile-Time `eval% srRes` Splicing (`163/163` `.res` Witnesses)**:
   ```lean
   def srRes (cfg : Config) (code : List (BitVec 32)) (fuel : Nat) : Result :=
     match symRun cfg code 0x1000#64 fuel with
     | some r => r
     | none => ⟨SymState.init, .c 0x1000#64, .fuel, 0, 0⟩
   ```
   Each pair becomes:
   ```lean
   abbrev cu200.res := eval% srRes {noAlias:=true} (bs 200 9) 9
   theorem cu200 : symRun {noAlias:=true} (bs 200 9) 0x1000#64 9 = some cu200.res := rfl
   ```
   - `eval%` runs `srRes` at elaboration speed (`< 5 ms` total) and serializes the exact `Result` constructor tree via `Lean.ToExpr Result`.
   - `theorem <name> : ... := rfl` immediately kernel-verifies definitional equality (`symRun ... = some <name>.res`), and all 16 external references to `<name>.res` (`Alias29Joint*`, `Alias29RingExit`, `Alias29SrMerge`, `Alias29SrLazyPut`) see the identical ground `@[reducible]` `Result` term.
2. **Unified `mkStp`, `subAt`, `memNil`, and Zero-`decide` Shift Lemmas `eL*` / `eR*`**:
   - `mkStp` unifies `Stp image b n dest cl s (...)` across constant-offset (`bv_reloc_off`), positive-branch (`pcT`), and negative-branch (`pcF`) exits using trailing auto-params after the return type fixes `n`, `dest`, and `cl`. We preserve `refine ⟨_, mkStp ..., <rest>⟩` (not `exact`) so any trailing `?_` subgoals inside `<rest>` elaborate identically.
   - `subAt` adds `(h : idx + len ≤ code.length := by decide)` to `CodeAt.sub` (`160` call sites), `memNil` adds `(h : st.mem = [] := by rfl)` to `SymState.memEq_of_nil`, and `eL{1,2,3,4,5,6,16,32,48}` / `eR{16,32,45,48}` prove `BinOp.sll.eval x k#64 = x <<< k` by pure `rfl` (`264` call sites, eliminating `264` `(by decide)` invocations).

---

## 3. Replay Verification

Run:

```bash
python3 tools/replay_notes.py Carbon3Rs64Compaction2752
```

Expected deterministic output (registered in `docs/reduction/replay.toml`):

```text
RS64_SIM_OK files=15 res_pairs=163 stp_blocks=122 sub_calls=160 ev_rewrites=264
RS64_BYTES_OK raw_before=434193 raw_after=357081 raw_delta=-77112 r1_before=381977 r1_after=308368 r1_delta=-73609
```
