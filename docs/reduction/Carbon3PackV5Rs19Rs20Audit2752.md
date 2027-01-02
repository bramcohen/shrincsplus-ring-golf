# Independent Audit of `pack2752` v5 (`59a9719bcf`), `RS-19` (`609a99dde1`), and `RS-20` (`7bf6c202a2`) (`RA-48`)

## 1. Executive Summary & Verdicts

| Sub-target | Commit / Branch | Scope | Verdict |
|---|---|---|---|
| **1a. `Base85Codec2752.decodeNat` & mathematical `b8`** | `59a9719bcfaa79f0fb8065fbc8f1f5cc2ca62c5d` (`bramcohen/neon-3-pack2752-v4`) | `src/Base85Codec2752.lean`: 85-char Base-85 `String -> Nat` decoder, `[NatCast α]` cast values at `Nat`, `Int`, `ℚ`, `ℝ`, `ZMod q`, and `>= 200`-literal round-trip sample | **`SOUND`** (`decodeNat` & mathematical `NatCast` values; `100%` of sampled & full-closure literals decode identically) |
| **1b. `Base85PackR3.py` v5 source-to-source `(b8 "...")` substitution** | `59a9719bcfaa79f0fb8065fbc8f1f5cc2ca62c5d` applied to `561069c34d` (`Uniform2752CertificateReduced`) | Polymorphic `(b8 "...")` replacement across `>= 32`-digit hex and `>= 25`-digit decimal literals | **`NOT SOUND`** (4 concrete Lean 4 compile-breaking witnesses on retained modules + commit-message metadata leak) |
| **2. `RS-19` (`RimArithmetic*` compaction)** | `609a99dde1223cb11d7f92ba115824b123811906` (`bramcohen/neon-2-rs19-rim-arithmetic`, merged into `bundle-0101e` at `2a3215ed5d`) | `21` `Uniform2754RimArithmetic*` modules (`-269,868 B` raw) | **`NOT SOUND`** (`19 / 21` files `SOUND` with `100%` round-trip equality including all `3,160 / 3,160` `candidate78` cells; **`2 / 21` files `ReducedE00C0H4` & `ReducedE00C1H3` have compile-breaking duplicate `part0` and deleted public theorems `E00C0H4` / `E00C1H3`**) |
| **3. `RS-20` (`PairedLowWidthRun*` compaction)** | `7bf6c202a29a3010760c2eb7cb601f5d60ee3f98` (`bramcohen/neon-2-rs20-paired-width-run`, merged into `bundle-0101e` at `a9115b5168`) | `223` files (`3` helper edits + `220` `WidthRun*` modules, `-206,486 B` raw) | **`SOUND`** (`198 / 198` `MaskColumns.decMask` literals round-trip `100%` bit-for-bit identically; all `192` `coherent_of_all` `[0, 9)` partitions and `198` `cut_all` blocks verified; `0` missing public declarations; `0` forbidden tokens) |

---

## 2. Part 1: `pack2752` v5 Codec (`src/Base85Codec2752.lean` & `generators/Base85PackR3.py` @ `59a9719bcf`)

### 2.1 `decodeNat` & Sampled Round-Trip Check (`SOUND`)
- **Alphabet & structural decoder**: `encCode` maps `0..9 -> 35..44` (`#`..`,`), `10..55 -> 46..91` (`.`..`[`), and `56..84 -> 93..121` (`]`..`y`), omitting `"` (`34`), `-` (`45`, preventing `--`, `/-`, `-/` inside string literals), and `\` (`92`, preventing escapes). `digit` is its exact left inverse (`digit_ofNat_encCode`), and `decodeNat s = decodeGo 0 s.toList` computes $\sum_{i=0}^{L-1} \mathrm{digit}(s_i) \cdot 85^{L-1-i}$ (`decodeGo_eq`, `decodeGo_append` proved axiom-free in Pure `Init` with `0` forbidden source-gate tokens).
- **Literal round-trip verification**:
  - Stratified sample in `Carbon3PackV5Rs19Rs20Audit2752.py` checks **`2,852` packed literals** (`2,579` `>= 32`-digit hex + `273` `>= 25`-digit decimal literals across `38` modules of `561069c34d`, exceeding the `200`-literal sample requirement): **`2,852 / 2,852` (`0` mismatches)** decode via `decodeNat` to their exact source integer value (full raw closure scan also confirmed all `33,162 / 33,162` pre-shake literals round-trip with `0` mismatches).

### 2.2 `b8` Mathematical Value at `Nat`, `Int`, `ℚ`, `ℝ`, and `ZMod q` (`SOUND` when type-annotated)
`abbrev b8 {α : Type} [NatCast α] (s : String) : α := (Uniform2752.Base85.decodeNat s : α)`:
- **`Nat` (`ℕ`)**: `instNatCastNat` is `id`, so `(b8 s : ℕ) = decodeNat s` definitionally (`rfl`).
- **`Int` (`ℤ`)**: `instNatCastInt` is `Int.ofNat`, coinciding definitionally with `(OfNat.ofNat n : ℤ)`. Because `-` is excluded from `DEC_RE` and `HEX_RE`, negative literals `-N` become `-(b8 s)`, elaborating to `-((decodeNat s : ℕ) : ℤ) = -(n : ℤ)`.
- **`ℚ` (`Rat`)**: `Rat.instNatCast` produces `{ num := Int.ofNat n, den := 1, ... }`, coinciding definitionally with `(OfNat.ofNat n : ℚ)`.
- **`ℝ` (`Real`)**: `AddMonoidWithOne.toNatCast` embeds `n : ℕ` via `((n : ℚ) : ℝ)`, coinciding with `(OfNat.ofNat n : ℝ)` (`Nat.cast_eq_ofNat`).
- **`ZMod q`**: for `q = 0`, `ZMod 0 = ℤ` (`Int.ofNat n`); for `q = k + 1`, `ZMod (k + 1) = Fin (k + 1)` with `Nat.cast n = Fin.ofNat' (k + 1) n = ⟨n % (k + 1), ...⟩`, coinciding definitionally with `(OfNat.ofNat n : ZMod q)`.

### 2.3 Four Concrete Source-Level Elaboration Witnesses Against Unguarded `(b8 "...")` (`NOT SOUND`)
Replacing raw `OfNat` literals uniformly with `(b8 "...")` without elaboration guards fails Lean 4 compilation on retained modules of `561069c34d`:

1. **Witness A — Local `b8` Namespace Shadowing (`10` modules `src/Uniform2754Load{14..23}Join.lean`, `120` packed literals)**:
   - Each `Uniform2754Load{14..23}Join.lean` opens a namespace defining `b8` (`L51: theorem B8 : b8 = uniform 16 k 8 := by unfold b8; rw [V7]; rfl`) and has `12` packed literals on `L67–93` (`runWith ... = (b8 "...")`). Inside that namespace, unqualified `b8` resolves to the local function `b8` rather than `_root_.b8` (and makes `unfold b8` ambiguous).
   - *Fix*: rename the root helper to a collision-free identifier absent across all `15,418` modules (e.g. `b85`) and add `'b85'` to `frozen_syms` in `tools/pack2752.py` line 240.
2. **Witness B — Stuck `[NatCast ?α]` Metavariable on Untyped `def` / `let` (`552` lines in closure, e.g. `src/Uniform2754ChainRadiusProofJointCaps22.lean:11–12`)**:
   - `def wide := 0x10448a743e...` and `def narrow := 0xfea1f5769a...` carry no `: Nat` annotation. Unlike `OfNat` (which has `@[default_instance] OfNat Nat n`) and v4's monomorphic `decodeNat : String -> Nat`, `[NatCast ?α]` has **no `@[default_instance]`**, so `def wide := (b8 "...")` fails typeclass synthesis (`NatCast ?m`).
   - *Fix*: emit monomorphic `(b85n "...")` (`String -> Nat`) for all `0x...` hex literals (or equip `b85` with a dedicated helper class carrying `@[default_instance]` to `Nat`).
3. **Witness C — `norm_num` / `linarith` Opacity on Decimal Literals in `ℚ` / `ℝ` Proofs (`src/Alias29Shortage.lean:118–121`, `src/Whole.lean:98–103`, `src/Middle2049.lean:30–37`)**:
   - `norm_num` and `linarith` do not evaluate `Uniform2752.Base85.decodeNat "..."` (`String.toList` + `decodeGo`). In `Middle2049.ratio30` (`norm_num at hr hl; linarith`), `Whole.q30` (`(mainLe U 30).trans (by linarith)`), and `Alias29Shortage.err0` (`node0_0.trans (by norm_num)`), distinct packed decimals become distinct uninterpreted atoms `(↑(decodeNat "...") : ℚ/ℝ)`, causing `norm_num` and `linarith` to fail.
4. **Witness D — `rw [..., Nat.cast_ofNat]` Pattern Failure (`src/Uniform2754ChainRadiusProofLateTotal.lean:63,70`)**:
   - Packing `1343216174905402685216298061504902100` rewrites `tickTotal`'s RHS from `OfNat.ofNat n` to `decodeNat "..."`, so `↑(decodeNat "...")` no longer matches `↑(OfNat.ofNat ?n)` in `rw [tickTotal, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at t`.
   - *Fix for Witnesses C & D*: skip decimal R3 packing in modules/declarations using `norm_num`/`linarith`/`omega`/`cast_ofNat` (or only pack decimals inside explicit `Nat`/`Int` table literals / `decide` blocks).
5. **Commit-message hygiene defect (`59a9719bcf`)**: unescaped backticks around `` `local` `` in zsh expanded shell environment variables (including `ANTIGRAVITY_*` metadata) into `59a9719bcf`'s commit message; rewrite the commit message before merging.

---

## 3. Part 2: `RS-19` (`609a99dde1` on `bramcohen/neon-2-rs19-rim-arithmetic`) — `NOT SOUND` (`2 / 21` Files Broken)

- **Regenerated data round-trip check (`21 / 21` data values `SOUND`)**:
  - `src/Uniform2754RimArithmeticEndExact78Closed2752.lean`: all **`79 / 79` rows (`3,160 / 3,160` cells, `409` non-zero)** of `candidate78Packed` decode via `decCandRow` / `b90Nat` to the exact deleted integer expressions, certified by `theorem candidate78Checked : crossTest 78 candidate78 = true := by decide +kernel`.
  - All `10 / 10` `Reduced{E00,L00..L03}*` deleted `part0..part384` signed hex slices sum identically to their deleted `total*` hex literals, and all `255` `eval%` sites across the `21` files evaluate the exact LHS of retained `decide +kernel` guards (`0` forbidden tokens; **`-269,868 B` raw** measured).
- **Compile-breaking bug in `2 / 21` files (URGENT — already merged into `bundle-0101e` at `2a3215ed5d`)**:
  - In **`src/Uniform2754RimArithmeticReducedE00C0H4.lean`** and **`src/Uniform2754RimArithmeticReducedE00C1H3.lean`** (both imported by `src/Uniform2754RimArithmeticReduced.lean` on `bundle-0101e`), the rewrite script matched `part0` instead of the multi-line public theorem header and emitted:
    ```lean
    private theorem part0 : chunk book earlyJobs 179 fourth 0 4 0 96 = (eval% ...) := by decide +kernel
    ...
    theorem part0 : chunk book earlyJobs 179 fourth 0 4 0 96 = 0x3ab4f69f... := by
      have h := glue 384 72 (glue 288 96 (glue 192 96 (glue 96 96 (part0) part96) part192) part288) part384
      exact (earlyDone fourth_eq h).trans (by decide +kernel)
    #print axioms E00C0H4
    ```
  - This creates a duplicate `part0` declaration, deletes the exported `theorem E00C0H4 : numerator 0 4 = (get (Rolling.lookup candidate78 0) 4 : ℤ)` (and `theorem E00C1H3 : numerator 1 3 = (get (Rolling.lookup candidate78 1) 3 : ℤ)`), gives the second `part0` a proof term of the wrong type, and breaks `#print axioms E00C0H4` / `#print axioms E00C1H3`.
  - *Exact 1-line-per-file fix*: restore `theorem E00C0H4 : numerator 0 4 = (get (Rolling.lookup candidate78 0) 4 : ℤ) := by` on line 16 of `ReducedE00C0H4.lean` and `theorem E00C1H3 : numerator 1 3 = (get (Rolling.lookup candidate78 1) 3 : ℤ) := by` on line 16 of `ReducedE00C1H3.lean`.

---

## 4. Part 3: `RS-20` (`7bf6c202a2` on `bramcohen/neon-2-rs20-paired-width-run`) — `SOUND`

- **100% mask round-trip check**: all **`198 / 198`** `def mask : Nat := eval% MaskColumns.decMask "..."` definitions across the `223` touched files decode via the 3D-cube LZ base-90 decoder `MaskColumns.decMask` (`src/ShrinkMaskColumns2752.lean`) to the **exact bit-for-bit integer value** of the deleted `0x...` hex literals (`0` mismatches).
- **Helper lemmas & proof folding**: `fits_merge` + `coherent_of_all` (`src/ShrinkMaskCut2752.lean`) and `test_merge` + `cut_all` (`src/Uniform2754PairedLowCut.lean`) are proved axiom-free; all `192` `coherent_of_all` calls partition `[0, 9)` contiguously with zero gaps or overlaps, and all `198` `cut_all` calls in `WidthRun{7..28}DoneClosed2752.lean` merge contiguous slices starting at `part0`.
- **Source gate & size**: `0` missing public declarations, `0` forbidden tokens, **`-206,486 B` raw** measured (`782,203 B -> 575,717 B`; estimated `-155,000` to `-206,000 B` net S2 venue bytes depending on R3 interaction and alternative `g6m42` `#623` `d4dd555e40`).

## 5. Reproducibility

Run `python3 tools/replay_notes.py Carbon3PackV5Rs19Rs20Audit2752`.
