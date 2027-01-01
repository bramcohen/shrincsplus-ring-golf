# Joint `pieceBound`, `L.markers` Term Survival (`embed`), and `Fresh.Priced` (`prefixSpec`) at 2,752 (`6.2.2.10`–`6.2.2.12`)

- **Reproducer & Falsification Suite**: [JointPieceBoundCheck2752.py](scripts/JointPieceBoundCheck2752.py) ([SHA-256](scripts/JointPieceBoundCheck2752.sha256))
- **Scope**: Unified check, exact Lean statements, and transcription-grade paper proofs closing **`price` (`pieceBound` / `concreteGroupMean`)**, **`embed` (`L.markers` survival + nontriple rank-tagged `Concrete.Idx G`)**, and **`prefixSpec` (`BandOrder.ties` + `Fresh.Priced` on all physical exits)** for `FibreStagedModel` (`6.2.2.10`–`6.2.2.12`).

---

## 1. Stage 2a — Cheapest Falsifying Check & Two Design Catches Fixed Before Lean

Running `python3 -B docs/reduction/scripts/JointPieceBoundCheck2752.py` executes `520,577` exact rational and geometric checks across all `3` widths `u ∈ {16, 32, 64}` and `25` loads `q ∈ 4..28`:

1. **Exact Interval Factorization & `ownerCancel` Identity (`4,096` full helper-tape states)**:
   - Verifies exact equality between brute-force helper-owner/turn-word expectation (normalized by `(u - 1)^{q - |I|}` as in `startMean`) and the interval product `common * κ * ∏ T(xf, y)` across disjoint `[0, 45)` bit intervals (initial center agreement + divergence bit, fresh helper starts, dated extra arrival + run bits, and chained root/exit transitions).
2. **Falsification Catch #1 — `OuterKey` vs `OccurrenceFiber` Boundary (fixes provisional `d40fad05ed` `RecordEncoder`)**:
   - In `d40fad05ed` (`src/Uniform2752InteriorJointRecordEncoder.lean:24-39`), `small : InjTuple 28 Marker` and `terms : Fin 44 → OrdTerm` were placed inside `OuterKey` while `OccurrenceFiber` lacked active-site witness labels and `OuterKey` lacked token divergence dates, `physicalMask`, and `nearBranch`.
   - **Falsification**: Putting `small` and `terms` inside `OuterKey` while `(F v).cap = M.total I_roots b` sums over all `plan : M.Plan I_roots` multiplies `∑_{v : OuterKey} (F v).common * (F v).cap` by `∏ |L.markers t| > 1` (demonstrated in `check_2(a)`), and omits the witness labels needed to define `(embed xf).label` and the per-label interval partition `D : Intervals J (Fin q) 45`.
   - **Verified Fix**:
     - **`OuterKey` (`v`)** holds ONLY the label-free token & near-mode skeleton: `(core : Core k, masks : Fin 11 → Fin 16, nearBranch : NearBranch, extraDates : Fin 44 → Fin 15, tokenExits : TokenId → Fin 45)`.
     - **`OccurrenceFiber` (`xf`)** holds the monomial choices + witness/extra/guard labels: `(largeArcs, small, terms, reqLabels, compulsoryLabel, guards, extras)` (with `concreteRecover` still recovering `TermIndex q` and `guards` uniquely per draw `(a, r)` so per-draw fiber multiplicity remains `≤ 1`!).
3. **Falsification Catch #2 — Rank-Tagged First-Root Indices in `Concrete.Idx G` (fixes nontriple `rank : ι → ℕ` in `88288617d9` `ConcreteLayout`)**:
   - In `discountedMass` (`src/Uniform2752InteriorJointDiscountedMass.lean:55-60`), `rank : ι → ℕ` is a **single global function of `y : ι`** (independent of `m ∈ L.model.Mon L.first`) that must map every `m ∈ L.model.Mon L.first` bijectively and chronologically onto `Finset.range m.card` (`number` and `markers` hypotheses) while making the Role 3 deduction `d y = (c_a or c_a - e_a) + rank y` a function of `y` alone.
   - **Falsification**: Un-tagged `VArc` fails on any two valid large profiles where the same arc sits at different chronological positions, e.g. `S₁ = {(1, 1), (3, 7)}` (needs `rank (3, 7) = 1`) vs `S₂ = {(1, 1), (2, 3), (3, 7)}` (needs `rank (3, 7) = 2`), and ordered small-marker lists `Fin k → Small.Marker` require position tags so `Finset ι` monomials preserve tuple order (`FirstLists.coeff_eq`).
   - **Verified Fix (`2,337` monomials tested in `check_2(c)`)**: Replace bare `VArc` in `Concrete.Idx G` by:
     `LargeIdx := VArc × Fin 28` (`rank (a, r_l) := r_l.val`) and `SmallIdx := (Fin 28 × Small.Marker) × Fin 29 × Fin 28` (`BandEncoding.Encoding`'s exact tag domain, with `rank ((i, m), sz, r_s) := sz.val + r_s.val`).
     This plugs directly into `Sieve.Small.Encoding` + `FirstLists` (`FirstLists.read` recovers `S` identically without subset-indexing `Idx G`!), keeps `Idx G` finite and small, and makes global `rank : Idx G → ℕ` strictly chronological and bijective onto `range (|S| + k)`.
4. **`L.markers` Term Survival (`900` early `(q, t)` pairs / `236,700` `MKey` bounds + `538` late `EndTree` marks)**:
   - Every nonzero `OrdTerm` on an unresolved non-free slot `t ∈ A ∪ R` survives into `L.model.Mon t` (`{.inl t}` for `.direct`, `{.inr (.inl t)}` for `.outer`, `Later.family` via `Later.vector_eq` for `.earlyPoly m` at `j < t ≤ 35`, and `EndTree.forest` via injective `Concrete.Data.mark t` into `pool t` for `.lateTree m` at `36 ≤ t ≤ 43`), while `t ∉ A ∪ insert L.first R` (resolved or freed slots) forces `OrdTerm.unit` (`slotMass = 1`, `0` sites). At `t = 35`, `Grid.occupied` already excludes `Grid.removed 35 k` (`age = 7, x ∈ {0, 128}`).
5. **Same-Date Separation (`BandOrder.ties`, `1,024` 9-bit word checks + `252` near-endpoint checks) & Exhaustive `Fresh.Priced` (`278,720` checks)**:
   - Confirmed zero same-date site collisions across active `present` sites (after freeing the unique `firstTurn` slot or handling `siteA` via compulsory/separate branch), and confirmed `Fresh.Priced` across all fresh starts (`202,851` checks), universal `d ≥ 11` lag caps (`71,715` checks), short token run exits (`t_div / 4 < 9` for all `d ∈ {9, 10}`), and separate immediate exits (`exitUnit = 1` at `d = 10`, `d ≥ 10` at guard `s = 44`).
