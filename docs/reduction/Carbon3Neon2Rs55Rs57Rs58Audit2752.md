# Independent Audit of `neon-2` Compactions `b587dcae0d` (`RS-55`), `82b908cbc4` (`RS-57`), and `310c4bdd04` (`RS-58`)

**Auditor:** `carbon-3` (`worker-c3`)
**Replay Verifier:** `docs/reduction/scripts/Carbon3Neon2Rs55Rs57Rs58Audit2752.py`

## 1. Executive Summary & Verdicts

All three `neon-2` compaction commits touch **100% reachable** modules in the `Uniform2752CertificateReduced` + `Images2752` dependency closure (`94 / 94` files reachable; `0` new files added, so `lakefile.toml` `globs` requires no changes), introduce **0** forbidden Lean tokens or `maxHeartbeats 0` overrides, introduce **0** `check_submission.py` comment-stripper string hazards (`--`, `/-`, `-/` or ASCII `'-'`), preserve **100%** of public theorem and definition statements, and round-trip **100%** of encoded data values bit-for-bit identically.

| Target Commit | Task | Files (`Reachable`) | Raw Bytes (`Before -> After`, Delta) | Post-`pack2752` v6 `R3+R1` (`Before -> After`, Delta) | `μG` Cost | Open Hypotheses Changed | Verdict |
|---|---|---|---|---|---|---|---|
| `b587dcae0da04e7e90951ba119c592b814518adc` | `RS-55` (`LateDirect*` proofs) | `62` (`62/62`) | `375,501 -> 280,298 B` (**`-95,203 B` measured**) | `323,087 -> 230,150 B` (**`-92,937 B` measured**) | `0 μG` | None (`0`) | **`SOUND`** |
| `82b908cbc442f88b85d4b74a164f05c50ae88409` | `RS-57` (`InteriorFoldBook4..28`) | `26` (`26/26`) | `145,356 -> 48,546 B` (**`-96,810 B` measured**) | `136,157 -> 43,618 B` (**`-92,539 B` measured**) | `0 μG` | None (`0`) | **`SOUND`** |
| `310c4bdd0412189cbb724c54a9ff2e5a8edf1c93` | `RS-58` (`6` `Nat`/`Params` tables) | `6` (`6/6`) | `139,655 -> 91,692 B` (**`-47,963 B` measured**) | `116,326 -> 85,569 B` (**`-30,757 B` measured**) | `0 μG` | None (`0`) | **`SOUND`** |
| **Combined Total** | **`RS-55 + RS-57 + RS-58`** | **`94` (`94/94`)** | **`660,512 -> 420,536 B`** (**`-239,976 B` measured**) | **`575,570 -> 359,337 B`** (**`-216,233 B` measured**) | **`0 μG`** | **None (`0`)** | **`SOUND`** |

---

## 2. Per-Commit Audit Details

### 2.1 `b587dcae0da04e7e90951ba119c592b814518adc` (`RS-55`: `LateDirect{Charges,Dates,State,Pool}*`) — **`SOUND`**

- **Scope & Reachability:** Modifies `62` files (`22` `LateDirectCharges7..28`, `13` `LateDirectDates16..28`, `22` `LateDirectState7..28`, `5` `LateDirectPool1..5`; note the commit message subject states `68` files while the actual diff touches `62` files). All `62 / 62` files are reachable from `Uniform2752CertificateReduced` + `Images2752`.
- **Statement & Proof Preservation (`100%` Exhaustive Check):**
  - Introduces `289` `@[reducible]` `private abbrev` shorthands (`P0..P5` in `LateDirectCharges*` and `LateDirectDates*`; `R` and `Q` in `LateDirectState*`; `T` in `LateDirectPool1..5`) and `3` `private theorem pT` proof helpers in `LateDirectPool1..3` (where `1 ≤ n ∧ n ≤ 3` holds for `Idle.pooled`).
  - Unfolding the local `private abbrev` definitions across all **`3,565 / 3,565`** public theorems reproduces the exact parent (`fd9c27ff72`) theorem names, binder signatures, and type statements character-for-character. Because `abbrev` carries `@[reducible]` in Lean 4, every downstream consumer sees definitionally identical types without explicit unfolding.
  - All `def` bodies (`keptRows*`), imports, `namespace`/`end` blocks, `open` directives, and `set_option` headers are `100%` unchanged.
- **`pack2752` v6 (`8563cb19bc`) Pipeline Interaction:**
  - `tools/decl_shake.py` (`R4`) recognizes `private abbrev` and `private theorem` headers and retains all `292` local helpers referenced by the `3,565` public theorems.
  - Although `LateDirectCharges16..28` and `LateDirectDates16..28` share namespaces `Uniform2754.LateProduct.Fast.Bank.Run.Shared.N16..N28` (both defining `private abbrev P0..P5`) and `LateDirectPool1..5` share namespace `Uniform2754.LateProduct.Fast.Bank` (defining `private abbrev T` / `private theorem pT`), `generators/ReaderPack41.py` (`R2++`) extracts `private` declaration names qualified by active namespace into `names` and enforces `occupied[g].isdisjoint(names)` before coalescing, preventing any packed duplicate-declaration collision.
- **Gates & Measured Savings:** `0` forbidden tokens, `0` string literals, `0` `maxHeartbeats 0`; **`-95,203 B` raw** (`375,501 -> 280,298 B`) and **`-92,937 B` post-v6 `R3+R1`** (`323,087 -> 230,150 B`) measured.

### 2.2 `82b908cbc442f88b85d4b74a164f05c50ae88409` (`RS-57`: `Uniform2752InteriorFoldBook4..28` + `Caps`) — **`SOUND`**

- **Scope & Reachability:** Modifies `26` files (`src/Uniform2752InteriorFoldBookCaps.lean` + `25` `src/Uniform2752InteriorFoldBook4..28.lean`). All `26 / 26` files are reachable from `Uniform2752CertificateReduced` + `Images2752`.
- **Codec Bijection & `100%` Value-for-Value Round-Trip:**
  - Appends `decB87`, `decList87`, and `decXS` in `namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books` at the bottom of `Uniform2752InteriorFoldBookCaps.lean`, leaving `100%` of existing `Contacts.Cover` declarations and theorems (`coverageBook`, `#print axioms coverageBook`) untouched.
  - `decB87` maps printable ASCII `35..126` excluding `'"'` (`34`), `','` (`44`), `'-'` (`45`), `';'` (`59`), `'\\'` (`92`), and `'|'` (`124`) bijectively onto `0..86`; `decXS` splits on `';'` and `'!'`-free `'|'` (`[cnt, a, b] => List.replicate (decB87 cnt) (decList87 a, decList87 b)`).
  - Exhaustive decoding across all `25 / 25` `InteriorFoldBook4..28` files matches parent (`2cb6ad174f`) **`25 / 25` `u : ℕ` integers, `25 / 25` `d : ℕ` integers, and `1,100 / 1,100` `xs : List (List ℕ × List ℕ)` rows** bit-for-bit.
  - All `75 / 75` public theorems (`valid'`, `good'`, `book`) and `by decide +kernel` / `witnessed good'` proofs are `100%` unchanged, and `u`, `d`, `xs` carry explicit `: ℕ` and `: List (List ℕ × List ℕ)` type annotations matching `Lean.ToExpr`.
- **Gates & Measured Savings:** `0` forbidden tokens, `0` `--`/`/-`/`-/` string-comment hazards, `0` ASCII `'-'` bytes in any string literal, `0` `maxHeartbeats 0`; **`-96,810 B` raw** (`145,356 -> 48,546 B`) and **`-92,539 B` post-v6 `R3+R1`** (`136,157 -> 43,618 B`) measured.

### 2.3 `310c4bdd0412189cbb724c54a9ff2e5a8edf1c93` (`RS-58`: `6` Pure-`Nat` / `Params` Literal Tables) — **`SOUND`**

- **Scope & Reachability:** Modifies `6` files (`src/LateDirectSixFees.lean`, `src/Second.lean`, `src/Uniform2752LargeSweepBudget.lean`, `src/Uniform2754ChainGuardSeeds.lean`, `src/Uniform2754LateProductBanks.lean`, `src/Uniform2754OrdinaryGapLimits.lean`). All `6 / 6` files are reachable from `Uniform2752CertificateReduced` + `Images2752`, and all `6` sit in distinct namespaces (`...Rows.Six`, `Short2755.Second`, `...Reentry.LargePort`, `Uniform2754.ChainGuard`, `Uniform2754.LateProduct`, `...Ordinary2754`), so `private def B` has zero cross-file collision surface.
- **Codec Bijection, Type Context, & `100%` Token-for-Token Round-Trip:**
  - `B` / `decB89` maps printable ASCII `35..126` excluding `'"'` (`34`), `','` (`44`), `'-'` (`45`), and `'\\'` (`92`) bijectively onto `0..88`.
  - In `Uniform2754LateProductBanks.lean`, `Params` (`src/Uniform2754LateProductPeakRaw.lean`) has six `Nat` fields (`X Y Z P Q R : Nat`), so `private def mkP (a b c d e f : Nat) : Params := ⟨a, b, c, d, e, f⟩` and `private instance : Lean.ToExpr Params` (`Lean.mkApp6 (Lean.mkConst ``mkP) (Lean.mkRawNatLit a) ...`) construct well-typed `Params` expressions that unfold cleanly in the kernel.
  - Exhaustively decoding all **`632` `(eval% B "...")` `Nat` literals** across the first 5 files and all **`1,056` `Params` 6-tuples (`6,336` `Nat` fields across `176` `eval% decP` arms = `6,968` `Nat` values total)** in `Uniform2754LateProductBanks.lean`, and removing only `import Mathlib.Tactic.Eval` plus the `private` decoder block, reproduces **100% of all `6 / 6` parent (`fd9c27ff72`) files token-for-token**.
  - Every `eval%` site occupies a monomorphic `Nat` / `List Nat` / `List (Nat × Nat)` / `List Params` expected-type position (`numerator`'s `let v : List ℕ`, `Mt`/`Mf : List (List Nat)`, `Data.exps : List (Nat × Nat)`, `sweepNumerators : List (List ℕ)`, `seed0..3 : ℕ → ℕ`, `banks : List Params`, `cap3..27 : ℕ`, `gaps3..27 : ℕ`), with `0` polymorphic `OfNat` coercion hazards and `0` changed theorem statements.
- **Gates & Measured Savings:** `0` forbidden tokens, `0` `--`/`/-`/`-/` string-comment hazards, `0` ASCII `'-'` bytes in any string literal, `0` `maxHeartbeats 0`; **`-47,963 B` raw** (`139,655 -> 91,692 B`) and **`-30,757 B` post-v6 `R3+R1`** (`116,326 -> 85,569 B`) measured.
