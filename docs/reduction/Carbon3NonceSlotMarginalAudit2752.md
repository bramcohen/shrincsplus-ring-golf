# Independent Audit of `NonceSlotMarginal2752` (`6bc9c501c2`, `R.14.1`)

Audited paper: `docs/reduction/NonceSlotMarginal2752.md` at `6bc9c501c22ceaaedad80d73b38600a5124ccd37` on `origin/bramcohen/astra-w23-nonce-bundle` (transcribed in `src/Uniform2752NonceSlotCount.lean` and `src/Uniform2752NonceSlotMarginal.lean` at `26753ee920b6e3b68e474a46bc6954a911df0f19`).
Executable check: `docs/reduction/scripts/Carbon3NonceSlotMarginalAudit2752.py` (`python3 tools/replay_notes.py Carbon3NonceSlotMarginalAudit2752`).

---

## 1. Verdict Summary: **ALL 5 CLAIMS `SOUND`** (`0` False Claims)

| # | Claim in `NonceSlotMarginal2752.md` (`6bc9c501c2`) | Verdict | Independent Verification & Exact Reasoning |
|---|---|---|---|
| **C1** | For finite nonempty `S, A, K, X` and `Y = K × X × Option FibTab`, the concrete posterior product `ker b h (s, a, y) = posteriorProductWt (U b h) (dec b h) (words b h) (s, a, y)` satisfies `∑ y : Y, ker b h (s, a, y) = ((card S : ℚ) * card A)⁻¹` independently at every `(b, h)`, even when `U`, `dec`, and `words` vary with `(b, h)` | **`SOUND`** | Verified against `ReaderPosteriorWeights2752.posteriorProductWt_seed_salt_mass`: whether `U b h s = false` (`fib? = none` carries mass `1`, `some _` carries `0`) or `U b h s = true` (`none` carries `0`, `∑ fib, posteriorWt (dec b h s) (words b h) fib = 1` including empty decoder fibers via `unifFiberWt`'s uniform fallback), summing over `(k, x) ∈ K × X` multiplies `(card S * card A * card K * card X)⁻¹` by `card K * card X > 0` (`[Nonempty K] [Nonempty X]`), yielding `((card S : ℚ) * card A)⁻¹` pointwise at every `(b, h, s, a)`. |
| **C2** | For `d = dk.dec b h : Fin dk.N → S × A × Y` and `label i = ((d i).1, (d i).2.1)`, `{i // label (d i) = (s, a)} ≃ Σ y : Y, {i // d i = (s, a, y)}` via `i ↦ ⟨(d i).2.2, i⟩` and inverse forgetting `y` | **`SOUND`** | Under Lean's right-associated product `S × (A × Y)`, `(d i) = ((d i).1, (d i).2.1, (d i).2.2)`. Forward proof reduces to `← i.property`; inverse proof projects `label` from `d i = (s, a, y)`; `left_inv` is `rfl`, and `right_inv` extracts `(d i).2.2 = y` via `congrArg (·.2.2)`, eliminates `y`, and closes by `rfl`. |
| **C3** | Every `(s, a)` fibre has rational mass `dk.N * ((card S : ℚ) * card A)⁻¹` and exact natural cardinality `k = dk.N / (card S * card A)` (with `k * (card S * card A) = dk.N`), requiring no hypothesis that `dk.N` is a prescribed denominator | **`SOUND`** | Summing `dk.count b h (s, a, y)` over `y : Y` via C2 and factoring `dk.N` out gives `(n : ℚ) = dk.N * ((card S : ℚ) * card A)⁻¹`. Since `S, A` are finite nonempty, `M := card S * card A > 0`, so `(M : ℚ) ≠ 0`, `((n * M : ℕ) : ℚ) = (dk.N : ℚ)`, hence `n * M = dk.N` in `ℕ` by `Nat.cast_injective`, and `n = dk.N / M` by `Nat.mul_div_cancel n pos`. |
| **C4** | Choosing `rank b h p : {i // label (d i) = p} ≃ Fin k` by cardinality gives `slots b h : Fin dk.N ≃ (S × A) × Fin k` with `(slots b h i).1 = label (d i)` by reduction and valid two-sided inverse via equality elimination and proof irrelevance | **`SOUND`** | `(slots b h i).1 = label (d i)` is `rfl`. `left_inv i` is `congrArg Subtype.val ((rank b h (label (d i))).symm_apply_apply ⟨i, rfl⟩)`. For `right_inv (p, r)`, `(rank b h p).surjective r` yields `⟨⟨i, hp⟩, rfl⟩`; eliminating `hp : label (d i) = p` unifies `⟨i, rfl⟩` and `⟨i, hp⟩` so `(rank …) ((rank …).symm r) = r`. |
| **C5** | For any fixed-ticket/prefix type `T` and `base : T → B`, `splitSlots base : (T × Tables D × Fin dk.N) ≃ (T × (S × A) × Fin k) × Tables D` sending `(t, h, i) ↦ ((t, slots (base t) h i), h)` is a bijection allowing `B_coord := T × (S × A) × Fin k` in `NonceDirectLaw2752` with **no** selector-stability requirement under table shifts | **`SOUND`** | Because `splitSlots` preserves both `t` (hence `base t`) and `h` in its codomain, `invFun` inverts `slots (base t) h` at the **exact same `(base t, h)`**, even when `slots b h` depends arbitrarily on `h`. Under `NonceDirectLaw2752`, `exchange` then swaps `(h, z)` at fixed `(t, (s, a), ordinal)`, eliminating `ker_same` and `shifted_live` completely. |

---

## 2. Exhaustive Model & Sharpness Checks (`Carbon3NonceSlotMarginalAudit2752.py`)

Verified on a concrete rational posterior-product model with `|B| = 2`, `|Tables D| = 8` (`16` distinct `(b, h)` pairs), `|S| = 3`, `|A| = 2` (`M = |S| · |A| = 6`), `|K| = 2`, `|X| = 2`, `|Option Answer| = 3` (with empty decoder fibers at `o = 2` on half of `(b, h, s)` triples to exercise `unifFiberWt`'s uniform fallback, and `U b h s` toggling between `false` and `true` across `(b, h, s)`), and unprescribed slot count `dk.N = 144` (`k = 144 / 6 = 24`), over `|T| = 4` (`4 × 8 × 144 = 4,608` lifted rows):
- `Flat ker` holds with exact `Fraction(1, 6)` seed-salt marginal across all `16 × 6 = 96` `(b, h, s, a)` quadruples;
- `group` bijection and exact divisibility `n = 24`, `24 · 6 = 144` hold on all `96/96` fibres;
- `slots b h` is a `144 ↔ 6 × 24` bijection with `(slots b h i)[0] == label(dec b h i)` on all `16 × 144 = 2,304` `(b, h, i)` triples, despite `dec b h` changing permutation order and live/dead status across all `16` `(b, h)` pairs;
- `splitSlots` is an exact `4,608 ↔ 4,608` bijection on `T × Tables D × Fin 144`;
- **3/3 hypothesis-sharpness ablations**: (i) empty `K` (`|K| = 0`) makes `∑ y, ker = 0 ≠ 1/6` (confirming `[Nonempty K] [Nonempty X]` in C1), (ii) omitting `unifFiberWt`'s empty-fiber fallback makes `∑ y, ker = 0 ≠ 1/6` on live slots whenever a decoder fiber is empty, and (iii) non-flat `(s, a)` marginal breaks uniform `fibre_card = k`.

---

## 3. Cost & Complexity Figures

- **Paper & Lean footprint of `NonceSlotMarginal2752` (`6bc9c501c2` / `26753ee920`)**: `2` Lean modules (`Uniform2752NonceSlotCount.lean` `65` LoC + `Uniform2752NonceSlotMarginal.lean` `69` LoC = `134` LoC `measured`, `0` forbidden tokens `measured`), `0 B` RISC-V binary delta (`measured`).
- **Audit replay runtime**: `0.02–0.08 s` (`measured`, pure Python stdlib `fractions.Fraction`).
