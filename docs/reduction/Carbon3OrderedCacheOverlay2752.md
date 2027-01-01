# Exhaustive `orderedCache` Free-Overlay Model & Falsifier (`R.14.1` Layer 6)

Complements `g6r7`'s paper `docs/reduction/ReaderPaintedCache2752.md` (`27e5230d2b` on `origin/g6r7/painted-cache`, `#556` item 21) and `#569` (`docs/reduction/ReaderColumnRepair2752.md`) without duplicating `g6r7`'s Lean/proof work, by independently building an exhaustive executable model of `orderedCache` (`Ordered.cache` in `src/Uniform2752NonceOrderedRequests.lean` and `src/Uniform2752NonceOrderedData.lean`) under `overlay A (MemberTab.tab t) z` (`A = freeP G.fams G.Δ G.sk` on `D`).
Executable check: `docs/reduction/scripts/Carbon3OrderedCacheOverlay2752.py` (`python3 tools/replay_notes.py Carbon3OrderedCacheOverlay2752`).

---

## 1. Verdict & Four-Tier Exhaustive Classification

**Direct answer**: **YES (`WHOLE-CACHE EQUALITY FALSIFIED` for unpinned `Vectors.readOne` / `Vectors.readPair`)** — even when `f.one` and `f.two` are the canonical `Vectors.readOne` and `Vectors.readPair` of `src/ReaderPhysicalRequests2752.lean` (not merely the artificial deep-seed `f.one` of `#569`), `(orderedCache d f v).readOne s x` and `(orderedCache d f v).readPair s t x y` **differ** across paired members `(t, v)` (`MemberTab.tab v = overlay A (MemberTab.tab t) z`) at free active ring packets, refuting `f.one v = f.one t` and `f.two v = f.two t` in `Uniform2752NonceOverlayCache.cacheOffMask` / `Uniform2752NonceWinnerOverlay.winnerCacheOffMask`. However, canonical `Cache.one` / `Cache.pair` (`Cache.examined`) never read a free packet, and `ReaderInstalledMiddle2752.paint` (`Menu.M`) erases raw replies completely across **all** `(f.one, f.two)` choices.

| Tier | Object Compared Across `MemberTab.tab v = overlay A (MemberTab.tab t) z` | Canonical `Vectors.readOne` / `readPair` | Arbitrary `f.one` (`#569` deep seed) | Zero-Pinned `f.one = 0, f.two = 0` (`#556` / `g6r7`) |
|---|---|---|---|---|
| **T1** | Whole `orderedCache d f` record (`c.readOne : Slot → Lab → BitVec 256`, `c.readPair`) | **`DIFFERS` (`1,042 / 1,045` overlays)** — explicit free-packet witnesses below | **`DIFFERS`** (mutates at every `(s, x)` when `z q_deep ≠ h q_deep`) | **`INVARIANT` (`0 / 1,045` diffs)** — `f.one v = f.one t = 0` by `rfl` |
| **T2** | Restricted candidate lists `c.one`, `c.pair`, and `c.examined : Physical.Examined Var` | **`INVARIANT` (`0 / 1,045` diffs)** — every queried ring packet satisfies `M.Presc` or lies outside `N0` | **`DIFFERS` (`514 / 1,045` overlays)** whenever `c.unary s ≠ []` | **`INVARIANT` (`0 / 1,045` diffs)** |
| **T3** | Installed middle `Menu.M = middle (ordinaryHash ·) (c.examined.data c.active)` & `freeP` | **`INVARIANT` (`0 / 1,045` diffs)** | **`INVARIANT` (`0 / 1,045` diffs)** | **`INVARIANT` (`0 / 1,045` diffs)** |
| **T4** | Downstream consumers (`Supplier.Agrees`, `Ordered.extract`, `orderedExamined`, `orderedInactive`, `orderedRanks`) | **`UNAFFECTED`** (none reads `Cache.readOne` or `Cache.readPair`) | **`UNAFFECTED`** | **`UNAFFECTED`** + reuses existing `winnerCacheOffMask` with `0` LoC edits |

---

## 2. Explicit Minimal Witnesses for Canonical `Vectors.readOne` / `Vectors.readPair`

Fix an active place `p` (`c.active p = True`) and an in-bounds site `s.site < (if s.row = 0 then 2 else 4) * owners p` (`fits p`):

1. **Witness W1A — Unexamined label at positive degree (`1 ≤ s.degree ≤ 7`, `x ∉ c.labels s`)**:
   - `Vectors.readOne s x` (`ReaderPhysicalRequests2752.lean:28`) evaluates `h (ringQuery r_u)` at `r_u = unary (widen (packed p)) s.row s.site (s.degree - 1) x`.
   - Low byte `(ringQuery r_u).2.toNat % 256 = 231` (`Uniform2754CallsAddress.Ring.packet`), so `¬ DirectGate.Direct (ringQuery r_u)` (`231 ∉ {0, 4}`), `¬ extraRecorded c (ringQuery r_u)` (`noExtra` at `c.active p`), and `¬ Gen G.sk (ringQuery r_u)`.
   - Because `isUnary c.active r_u` holds and `nextSlot r_u = s`, `M.decode (ringQuery r_u) = some r_u` (`gateAt = some ⟨3, r_u⟩`) with `M.cands r_u` restricted to `c.labels s`. Since `x ∉ c.labels s`, **`¬ M.Presc r_u`**, so **`ringQuery r_u ∈ freeP G.fams G.Δ G.sk`**. Under `z (ringQuery r_u) = h (ringQuery r_u) ⊕ 1`, **`(orderedCache d f v).readOne s x ≠ (orderedCache d f t).readOne s x`**.
2. **Witness W1B — Degree-`0` `ℕ` saturating subtraction (`s.degree = 0`, `x ∉ c.labels ⟨s.p, s.row, s.site, 1⟩`)**:
   - In Lean `ℕ`, `0 - 1 = 0 < 7`, so `Vectors.readOne ⟨s.p, s.row, s.site, 0⟩ x` passes `s.degree - 1 < 7` and queries `r_u = unary s.p s.row s.site 0 x` (`nextSlot r_u` has `degree = 1`) even though `c.unary s = []`! Whenever `x ∉ c.labels ⟨s.p, s.row, s.site, 1⟩`, `ringQuery r_u ∈ freeP` and `readOne s x` differs under `overlay`.
3. **Witness W1C — Unlinked half pair (`Vectors.readPair s t x y` at active `p`, `s.site / 2 < 2 * owners p`, `¬ linkedPair s₀ t₀ x y`)**:
   - Queries `r_h = half (widen (packed p)) (s.site / 2) x y` with `isHalf c.active r_h = True` and `¬ M.Presc r_h`, so `ringQuery r_h ∈ freeP` and `readPair s t x y` differs under `overlay`.
4. **Sharpness boundary (where canonical `Vectors.readOne` CANNOT differ)**:
   - At **inactive** `¬ c.active p` (`extraRecorded` places `ringQuery r` in `R` with `R.Presc = True`), **out-of-bounds** `s.site ≥ (if s.row = 0 then 2 else 4) * owners p` (`M.decode = none ∧ deepAt = none ⟹ ringQuery r ∉ N0`), **`s.degree ≥ 8`** (guard returns `0`), and **examined `i ∈ c.unary s`** (`0 < s.degree ∧ i.val ∈ c.labels s ⟹ M.Presc r_u = True ⟹ ringQuery r_u ∉ freeP`), `Vectors.readOne` is strictly invariant (`0` mismatches across all `1,045` tested overlays).

---

## 3. Reconciliation with `g6r7` (`ReaderPaintedCache2752.md` @ `27e5230d2b`) & Cost Figures

- Our exhaustive check (`109` domain queries, `20` exact `freeP` queries, `1,045` single-bit / full / dense `2^{10}` multi-bit overlays × `3` regimes = `3,135` middle-menu evaluations, `0 / 3,135` painted-middle mismatches) independently confirms `g6r7`'s `ReaderPaintedCache2752.md` theorem that `ReaderInstalledMiddle2752.paint` cancels arbitrary `f.one` / `f.two` differences at `Menu.M`.
- **Implementation impact (`measured` on `28e9b3f302`)**:
  - Pinning `f.one := 0, f.two := 0` in the `winnerOrdered` caller (`#556` item 21) satisfies `winnerCacheOffMask`'s `(one : f.one v = f.one t)` and `(two : f.two v = f.two t)` by `rfl` in **`0–4` LoC** (`estimated`) with **`0` edits** to `Uniform2752NonceOverlayCache.lean` or `Uniform2752NonceWinnerOverlay.lean` (`measured`, `0` other modules in `src/` read `Cache.readOne` or `Cache.readPair`), whereas proving `Menu.M` congruence without `f.one = f.one` (`ReaderPaintedCache2752.md`) takes **`40–90` LoC** (`estimated`) if arbitrary `OwnerInputs` must be accepted; RISC-V binary delta is **`0 B`** (`measured`) under both routes.
- **Replay runtime**: `0.04–0.15 s` (`measured`, pure Python stdlib).
