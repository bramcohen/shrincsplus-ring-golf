# `RS-15`: Compaction of Materialized `shrincs_block` Literals (`3281dac22a`) in the S2 Venue Tree

- **Ready-list item**: `RS-15` (`M` — compact materialized `shrincs_block` literals from `RS-01` @ `3281dac22a`, `+503 KB` raw; `#603`)
- **Author**: `carbon-3` (`worker-c3`, design-first per `carbon-common.md` — awaiting `primary` sign-off before writing Lean on `bundle-0101e`)
- **Target baseline**: `bramcohen/neon-3-shrincs-literals` @ `3281dac22a` (`224` modified literal-bearing modules + `1` deleted `Alias29RvTactic.lean` + `1` `lakefile.toml` = `226` touched files; **`224 / 224` literal-bearing modules are reached** by `Uniform2752Certificate2752` / `Uniform2752CertificateReduced` + `Images2752`).
- **Companion replay verifier**: `python3 tools/replay_notes.py Carbon3ShrincsLiteralCompact2752` (`docs/reduction/scripts/Carbon3ShrincsLiteralCompact2752.py`).

---

## 1. Exact Baseline & Sub-Component Measurements (`3281dac22a`)

Recall that the `32 MiB` (`33,554,432 B`) contest cap in `tools/pack2752.py` measures **uncompressed S2 venue `.lean` bytes** after `R4` (`decl_shake`) -> `R3` (`Base85PackR3`) -> `R1` (`MinSyntaxR1` delimiter tightening + identifier alpha-renaming) -> `R2` (`ReaderPack41` pack coalescing). Running `MinSyntaxR1` (`collect_rename_map` + `minify_source`) directly across all `224` certificate-reached literal modules in `3281dac22a` vs `3281dac22a^` yields:

| Configuration (`224` reached modules, `1,058` top-level + `2` nested = `1,060` sites) | Raw `.lean` Bytes | S2 (`MinSyntaxR1`) Bytes | `zlib -9` of S2 | S2 Delta vs `RS-01` (`3281dac22a`) | Basis |
|---|---:|---:|---:|---:|---|
| Pre-`RS-01` (`3281dac22a^`, custom `elab` + `Alias29RvTactic`) | `2,010,079 B` | `1,757,186 B` | `395,090 B` | `-453,509 B` *(has banned `elab`/`implemented_by`)* | **Measured** |
| **`RS-01` Baseline (`3281dac22a`, materialized ASTs)** | **`2,508,763 B`** | **`2,210,695 B`** | **`468,268 B`** | **`0 B`** (`+498,684 B` raw / `+453,509 B` S2 vs pre-`RS-01`) | **Measured** |
| **Tier 1: Zero-`eval%` `abbrev` Combinator DSL (`Alias29RvLit.lean`)** | **`2,280,053 B`** | **`1,993,808 B`** | **`457,744 B`** | **`-216,887 B` S2** (`-210,000` to `-222,000 B` range; `-228,710 B` raw) | **Measured** |
| **Tier 2 (Recommended): Pure `eval%` + Existing `Alias29Rv` `ToExpr` (`Alias29RvEval.lean`)** | **`2,093,594 B`** | **`1,821,870 B`** | **`408,507 B`** | **`-388,825 B` S2** (`-385,000` to `-418,000 B` range; `-415,169 B` raw) | **Measured** |

### Why Naive CSE & Register-Tuple Helpers Buy Nothing (Measured Negative Controls)

1. **Intra-block expression CSE (`0 B` additional saving — measured)**:
   - `RS-01` (`3281dac22a`) *already* emits per-block DAG CSE (`2,053` `let eN : E := ...` bindings across `15,756` DAG `E`-constructor nodes).
2. **Multi-register update tuple helpers (`-2,000` to `+1,500 B` net S2 range — measured break-even/negative)**:
   - Across the `943` `{ RegFile.init with ... }` records, there are **`386` distinct updated-register subsets** (the top subset `('r7',)` occurs `46` times; `('r6',)` `33` times; `('r5',)` `27` times; `('r6', 'r7')` `22` times). After replacing `RegFile.init` with a 3-char `abbrev RF0 := RegFile.init`, `MinSyntaxR1` minifies `{RF0 with r6:=a,r7:=b}` to just `4–5 B` of field syntax (`r6:=`, `,r7:=`) per modified register, so defining per-subset helper functions costs almost as many bytes as it saves.
3. **Dropping `abbrev <id>.res` (`NOT VIABLE` — `4,455` downstream uses measured)**:
   - Across `src/*.lean` at `3281dac22a`, downstream proofs reference `<id>.res` directly **`4,455` times** (e.g., `b0.res.obligs s`, `b0.res.toState s`, and `theorem j5 (s : MachineState) : (b5.res.toState s).pc = 4672#64 := rfl` in `src/Alias29Blocks.lean:111`). Therefore `<id>.res` **must remain an `abbrev` (reducible)** whose value is an explicit `Result` constructor term so projections reduce by `rfl` without unfolding `symRun`.

### Where the `+453,509 B` S2 Bloat Actually Lives (Measured Breakdown)

Because `MinSyntaxR1.py` freezes external namespaces (`ShrincsGolfCandidate.*`), structure fields, inductive constructors (`.bin`, `.reg`, `.x5`, `.c`, `.valid`, `.align8`, `.ne`, `some`, `none`), and `#64` widths:
1. **`1,058+` repeated `: ShrincsGolfCandidate.M167_2832.Machine.Rv.Result` type annotations**: `54 B × 1,058 = 57,132 B` raw (`55,016 B` S2 — completely untouched by `MinSyntaxR1`!).
2. **`2,053` `: E` type annotations on `let eN : E := (...)`**: `~12,300 B` raw (`~8,200 B` S2).
3. **`15,756` verbose constructor nodes** (`(.reg .x5)` = `11 B`, `(.c 0x408#64)` = `13 B`, `(.bin .add a b)` = `15 B`, `.valid ⟨(some (.reg .x5)), 0x408#64⟩ 1` = `38 B`) + **`148` repeated `{ noAlias := true }` records**: `~429,000 B` raw (`~390,000 B` S2).

---

## 2. Tier 2 Design (Recommended): Pure `Mathlib.Tactic.Eval` `eval%` Using `Alias29Rv.lean`'s Existing `Lean.ToExpr` (`-388,825` to `-418,000 B` S2)

### 2.1 Key Architectural Discovery: `Alias29Rv.lean` Already Derives `Lean.ToExpr` & Maximum Unshared Tree Size Is `464` Nodes

1. **Zero custom `ToExpr` code required**:
   - Inspection of `3281dac22a:src/Alias29Rv.lean` confirms that **all `14` RV symbolic AST types already carry `deriving ... Lean.ToExpr`**:
     - `Reg`, `WordOp`, `LoadKind`, `StoreKind`, `BinOp`, `UnOp`, `CmpOp` (lines `105–128`),
     - `E` (line `159`), `Addr` (line `282`), `Oblig` (line `360`),
     - `RegFile` (line `582`), `SymState` (line `681`), `Stop` (line `755`), and `Result` (line `762`).
2. **Exact tree-vs-DAG blowup check across all `1,060` sites (zero exponential blowup)**:
   - In `Alias29RvTactic.lean`, `resultToExprSharedUnsafe` used `ptrAddrUnsafe` pointer hashing. A natural question is whether standard pure `deriving Lean.ToExpr` (which expands `Result` as a tree without `let` bindings) blows up on deep blocks.
   - We measured the exact unshared `E`-tree node count when expanding all `2,053` `let eN` bindings across every site in `3281dac22a`:
     - Total DAG `E`-nodes across all sites: **`15,756`** (measured).
     - Total unshared `E`-tree nodes across all sites: **`26,802`** (`1.70×` mean expansion, measured).
     - **Maximum unshared `E`-tree nodes in any single site: `464` nodes** (`0` sites exceed `500` nodes, measured!).
   - Hence stock `Lean.ToExpr Result` produces tiny closed constructor terms (`≤ 464` `E`-nodes max) with **zero risk of kernel memory blowup**.
3. **Zero forbidden source-gate tokens (`GATE.axioms` / `RT-07`)**:
   - Uses standard `Mathlib.Tactic.Eval` (`eval%`), identical to `neon-2`'s `RL-35` (`276217032f`), `RL-36` (`7f43e7d91e`), and `RS-11` (`116bc0ac0b`) — **`0` hits** on `sorry|admit|native_decide|bv_decide|implemented_by|axiom|elab|macro|syntax`.
4. **Verified `MinSyntaxR1` lexer compatibility**:
   - Tested `MinSyntaxR1.minify_source` directly on `abbrev wide.res := eval% uR (sRT (block 85 38) (addr 85) 38)`: `MinSyntaxR1` outputs `abbrev wide.res:=eval% uR (sRT (block 85 38) (addr 85) 38)` (preserving the space after `%`).

### 2.2 Concrete `src/Alias29RvEval.lean` Helper (`~420 B` raw / `~290 B` S2)

Create `src/Alias29RvEval.lean`:

```lean
import Alias29RvPath
import Mathlib.Tactic.Eval

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
def emptyResult : Result := ⟨SymState.init, .c 0, .fuel, 0, 0⟩
abbrev uR (x : Option Result) : Result := x.getD emptyResult
abbrev sRT := symRun { noAlias := true }
abbrev sRF := symRun { noAlias := false }
abbrev pRT := pathRun { noAlias := true }
abbrev pRF := pathRun { noAlias := false }
end ShrincsGolfCandidate.M167_2832.Machine.Rv
```

Each materialized site in the `224` files is then mechanically rewritten from `5–35` lines into `2` lines:

```lean
abbrev wide.res := eval% uR (sRT (block 85 38) (addr 85) 38)
theorem wide : sRT (block 85 38) (addr 85) 38 = some wide.res := by rfl
```

- **Kernel verification**: `eval%` evaluates `uR (sRT ...)` at elaboration time into an explicit `Result.mk ...` constructor `Expr`, binds it to the reducible `abbrev wide.res`, and `by rfl` checks `sRT (block 85 38) (addr 85) 38 = some wide.res` inside the Lean kernel (`propext`-free pure kernel reflexivity, identical to `3281dac22a`).
- **Optional per-module `runB` wrapper (`-22,000` to `-30,000 B` extra S2 saving)**: in modules with `≥ 4` `(block i n) (addr i) n` calls, adding `private abbrev rB i n := symRun (block i n) (addr i) n` (or `sRT (block i n) (addr i) n`) avoids repeating `(block i n) (addr i) n` across the `abbrev` and `theorem` lines, extending the measured `-388,825 B` S2 saving up to **`-410,000` to `-418,000 B` S2** (estimated for the `rB` add-on, `-388,825 B` already measured without `rB`).

---

## 3. Tier 1 Fallback Design: Zero-`eval%` Pure `abbrev` Combinator DSL (`-216,887 B` S2 Measured)

If `primary` prefers **zero `eval%` calls** on the `224` machine modules (e.g., zero `Mathlib.Tactic.Eval` import in the machine/image layer and zero elaboration-time `symRun` interpreter evaluation beyond kernel `by rfl`), `src/Alias29RvLit.lean` (`~2,400 B` raw / `~1,650 B` S2) achieves **`-216,887 B` S2 (`-228,710 B` raw, measured)** using **only pure `abbrev`s** (`0` `eval%`, `0` forbidden tokens):

```lean
import Alias29RvPath

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
abbrev mkR (s : SymState) (pc : E) (st : Stop) (k c : Nat) : Result := ⟨s, pc, st, k, c⟩
abbrev RF0 : RegFile := RegFile.init
abbrev sRT := symRun { noAlias := true }
abbrev K (v : Word) : E := .c v
abbrev LD (a : E) : E := .ld a
abbrev X0 : E := .reg .x0   -- ... through X31 : E := .reg .x31
abbrev O0 (a b : E) : E := .bin .add a b  -- ... O1..Of for sub,sll,srl,sra,and,or,xor,remu,divu,mul,mulhu,sltu,slt,rem,div
abbrev S_b0 (a b : E) : E := .bin (.st .b 0) a b -- ... S_b0..S_b7, S_h0..S_w1, U_bu0..U_wu1, W_add..
abbrev MA (b : E) (o : Word) : Addr := ⟨some b, o⟩
abbrev MN (o : Word) : Addr := ⟨none, o⟩
abbrev V1 (b : E) (o : Word) : Oblig := .valid ⟨some b, o⟩ 1 -- ... V2, V4, V8, VN1..VN8
abbrev A8 (b : E) : Oblig := .align8 b
abbrev NE0 (o1 : Word) (b2 : E) (o2 : Word) : Oblig := .ne ⟨none, o1⟩ ⟨some b2, o2⟩
abbrev NES (b1 : E) (o1 : Word) (b2 : E) (o2 : Word) : Oblig := .ne ⟨some b1, o1⟩ ⟨some b2, o2⟩
end ShrincsGolfCandidate.M167_2832.Machine.Rv
```

Because every helper in `Alias29RvLit.lean` is an `abbrev` (`@[reducible]`), Lean's kernel unfolds them transparently during `by rfl` and in all `4,455` downstream `<id>.res` projections, requiring **zero edits to any proof outside the materialized `abbrev <id>.res` / `theorem <id>` pairs**.

---

## 4. Decision Question for `primary`

1. **Approve Tier 2 (`Alias29RvEval.lean` using `eval%` + existing `Alias29Rv` `Lean.ToExpr`, saving `388,825–418,000 B` S2 venue bytes)** — matches `RL-35`/`RL-36`/`RS-11`, `0` forbidden tokens, max tree size `464` nodes; **OR**
2. **Approve Tier 1 (`Alias29RvLit.lean` pure `abbrev` combinator DSL, saving `216,887 B` S2 venue bytes)** — `0` `eval%`, `0` `Mathlib.Tactic.Eval` import in the machine layer?

Once `primary` picks Tier 2 or Tier 1, `carbon-3` has the mechanical rewriter ready to apply cleanly on `bundle-0101e` (post-`RS-01` merge) in one pass and hand off the module probe list.
