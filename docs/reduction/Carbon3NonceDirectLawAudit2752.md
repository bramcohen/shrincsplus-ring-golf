# Independent Audit of `NonceDirectLaw2752` (`bb4599d010`, `R.14.1`)

Audited paper: `docs/reduction/NonceDirectLaw2752.md` at `bb4599d010b77074601b7c98dbe41545fbd11ac2` on `origin/bramcohen/astra-w23-nonce-bundle` (transcribed in `src/Uniform2752NonceColumnExchange.lean` and `src/Uniform2752NonceDirectLaw.lean` at `6630d843a513010d59fbe0d68960a03db6f73dec`, against `docs/reduction/ReaderRoomMarginal2752.md` and `docs/reduction/RoomDirectLawConsumers2752.md` at `d4e522ee80`).
Executable check: `docs/reduction/scripts/Carbon3NonceDirectLawAudit2752.py` (`python3 tools/replay_notes.py Carbon3NonceDirectLawAudit2752`).

---

## 1. Verdict Summary: **ALL 6 CLAIMS `SOUND`** (`0` False Claims)

| # | Claim in `NonceDirectLaw2752.md` (`bb4599d010`) | Verdict | Independent Verification & Exact Reasoning |
|---|---|---|---|
| **C1** | Coordinate-system interface on full finite space `E` (`split : E ≃ B × X`, `coin : B → Coins`, `mask : B → X → D → Prop`, `physical : B → X → X`, `install : Equiv.Perm (B × X)` with `coins e = coin (split e).1`, `mask b g = A`, `physical b g = overlay A (physical b h) z`, and `(coins (split⁻¹ (install (b,h))), orig (split⁻¹ (install (b,h)))) = (coin b, physical b h)` unrestricted to live rows) defines `sample e z := overlay A (physical b h) z` for `(b,h) = split e`, `A = mask b h` | **`SOUND`** | Well-typed for arbitrary finite `E, B`, finite `D` (`X = Tables D`), and arbitrary `live : E → Prop`; requires no `live` predicate inside the coordinate system itself. |
| **C2** | For each half-pair `(i, j)`, assuming on each live `u : {e // live e}` with `(b, h) = split u.val` that `mask b h = P.mask i j D u` and `physical b h` agrees with `P.fixedTable i j D u` **off** `P.mask i j D u`, `ColumnLaw.live_eq` holds pointwise by cases on `q ∈ P.mask i j D u` | **`SOUND`** | At `q ∈ P.mask i j D u` (`= mask b h`), both `sample u.val z q` and `overlay (P.mask i j D u) (P.fixedTable i j D u) z q` evaluate to `z q` (never reading `physical b h q` on-mask); at `q ∉ P.mask i j D u`, `sample u.val z q = physical b h q = P.fixedTable i j D u q`. |
| **C3** | `exchange : B × (X × X) → B × (X × X)` mapping `(b, (h, z)) ↦ (b, swapOverlay (mask b h) (h, z))` (`= (b, (overlay A h z, overlay A z h))` for `A = mask b h`) is involutive because `mask b (overlay A h z) = A` | **`SOUND`** | Let `g := overlay A h z` and `z' := overlay A z h`. By `stable`, `mask b g = A`, so the second pass computes `swapOverlay A (g, z') = (overlay A (overlay A h z) (overlay A z h), overlay A (overlay A z h) (overlay A h z)) = (h, z)` pointwise on `A` and `D \ A`. |
| **C4** | Conjugating `flip` (from `exchange`) and `last := prodCongr install (refl X)` via `enter := prodCongr split (refl X)` and `assoc : (B × X) × X ≃ B × (X × X)` yields `p : Equiv.Perm (E × X)` satisfying `(coins (p w).1, orig (p w).1) = (coins w.1, sample w.1 w.2)` for all `w ∈ E × X` | **`SOUND`** | Write `w = (e, z)` and `(b, h) = split e`, `A = mask b h`, `g = overlay A h z`, `z' = overlay A z h`. Tracing the six equivalences gives `p (e, z) = (split.symm (install (b, g)), z')`. Evaluating the installation identity at `(b, g)` (which requires the unrestricted all-row hypothesis, since `g` need not be live even when `e` is live!) gives `(coins (p w).1, orig (p w).1) = (coin b, physical b g)`. Rewriting `physical b g = overlay A (physical b h) z` (commutation) and `coin b = coins e` closes the identity. |
| **C5** | Restricting `p` to `{w : E × X // (coins w.1, sample w.1 w.2) = (c, y)}` gives a bijection onto `{e : E // (coins e, orig e) = (c, y)} × X` with inverse `(⟨e', he'⟩, z') ↦ ⟨p.symm (e', z'), …⟩` | **`SOUND`** | Forward membership follows by `(coins (p w.1).1, orig (p w.1).1) = (coins w.1.1, sample w.1.1 w.1.2) = (c, y)`. Inverse membership holds because at `w := p.symm (e', z')`, `p w = (e', z')`, so `(coins w.1, sample w.1 w.2) = (coins e', orig e') = (c, y)`. Both composites are `id` by `p.symm_apply_apply`, `p.apply_symm_apply`, `Prod.ext`, and `Subtype.ext`. |
| **C6** | Taking finite cardinalities yields `ColumnLaw.law` (`|source fibre| = |orig fibre| · |X|`) unconditionally — including when `|orig fibre| = 0` (`0 = 0 · |X|`), without cancelling a potentially zero factor and without requiring `exchange` or `install` to preserve `live` | **`SOUND`** | `Fintype.card_congr` + `Fintype.card_prod` applies directly to empty and nonempty fibres alike (`0 = 0 * |X|`), and `live` never appears in `p`, `read_perm`, or `fibre`. |

---

## 2. Consumer & Cross-Interface Notes

1. **Exact alignment with `SignLogInstalledGridColumn2752.ColumnLaw` and `RoomDirectLawConsumers2752.md`**:
   - `ColumnLaw P coins original` (`src/SignLogInstalledGridColumn2752.lean:37–43`) has the exact three fields `sample`, `live_eq`, and `law` discharged by `directLaw`.
   - Furthermore, `(C i j).sample` and `(C i j).count` also feed `SignLogInstalledGridTransport2752.room_of_transport` directly across any coin-preserving embedding `move : {e // live₀ e} ↪ E` (as used in `Uniform2752NonceMovedRoom.movedRoom` at `7d6977516c` with `move := liftedMove2752` and `aux := fun _ _ _ => Equiv.refl _`), avoiding any need to prove that `exchange` or `install` maps `range(liftedMove2752)` into itself.
2. **Sharpness of all four structural hypotheses (`Carbon3NonceDirectLawAudit2752.py`)**:
   - Exhaustively checked on a concrete finite model with `|D| = 4`, alphabet `GF(2)` (`|X| = 16`), `|B| = 12` (`|E| = 192`, `|E × X| = 3,072`), adaptive `h`-dependent mask `mask b h` (depending on a fixed off-mask control bit of `h`), non-eligibility-preserving `install` (`96/192` live rows, with `install` mapping `48` live rows to dead rows and `48` dead rows to live rows), and `|Coins| = 3` (`48` target `(c, y)` pairs: `16` nonempty fibres and `32` empty fibres):
     * `exchange` is involutive on all `3,072/3,072` triples in `B × (X × X)`;
     * `p` is a bijection on all `3,072/3,072` pairs in `E × X` and satisfies `read_perm` on `3,072/3,072` pairs (while flipping `live` on `1,536/3,072` pairs, confirming eligibility preservation is unnecessary);
     * `ColumnLaw.live_eq` holds on all `96 × 16 = 1,536` `(live u, z)` pairs even when `physical b h` differs from `P.fixedTable` on-mask;
     * `ColumnLaw.law` holds across all `48/48` `(c, y)` targets (`16` nonempty fibres + `32` empty `0 = 0 · 16` fibres, including both non-surjective `physical` fibres at `c ∈ {0, 1}` and unused coin `c = 2`);
     * **Ablations (4/4 witness counterexamples)**: Perturbing (i) `stable` breaks `exchange² = id` (`768/3,072` failures), (ii) `commute` breaks `read_perm` and `ColumnLaw.law`, (iii) `installed` on dead rows breaks `ColumnLaw.law` even though `installed` still holds on all `96` live rows (confirming the paper's remark that the equations must hold **without** restricting to live rows!), and (iv) off-mask `fixed` breaks `ColumnLaw.live_eq`.

---

## 3. Cost & Complexity Figures

- **Paper & Lean footprint of `NonceDirectLaw2752` (`bb4599d010` / `6630d843a5`)**: `2` Lean modules (`Uniform2752NonceColumnExchange.lean` `68` LoC + `Uniform2752NonceDirectLaw.lean` `64` LoC = `132` LoC `measured`, `0` forbidden tokens `measured`), `0 B` RISC-V binary delta (`measured`).
- **Audit replay runtime**: `0.02–0.08 s` (`measured`, pure Python stdlib).
