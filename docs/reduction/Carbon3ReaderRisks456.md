# Reader Risks #4 (`Factory`), #5 (`LocalRows`), and #6 (`perm pi`): Exact Statements, Falsification Checks, and Paper Design

## Stage 1 — Exact Lean Statements Needed

### 0. Consumer Boundary & Relationship Between the Two Frameworks on `astra-w22-nonce` (`90e738c019`)

At `Uniform2752ReaderPartialAssembly2752` (`cdb84ff76b`) / `Uniform2752ReaderVisitedUniform` (`19c400fb4a`), given the shared focused call family `C := paidFocusedCalls ... : LogRows.Calls D` from Reader Risks #2–#3 (`bramcohen/carbon-3-reader-risks-2-3` @ `5305702e78`, where `F := LogRows.failure hb C = productFail (L2752 D) (W2752 Ut₀ Us₀ Ub₀ Uo₀)`), closing `ReaderInputs` (`T`, `rep`, `hu`, `full`, `bounds`, `transfer`) requires:

1. **`TagInputs D Ut₀ Us₀ Ub₀ Uo₀`** (`Census 1.1.1.11`, `4.1`):
   - finite leaf carrier `Z : Type` (`[Fintype Z]`),
   - leaf law `L : Prep.Leaves (RawTable × Experiment.Seed D) Z` satisfying `rep : L.Represents (avgKeys nu (Experiment.original D))`,
   - selector kernel `sel : L.LiveLeaf (usable ∘ F) → Draw` (`T := L.tags (usable ∘ F) sel`, with `hu` and `full` already discharged by `TagInputs.{hu, full}` on `cdb84ff76b`);
2. **One common finite grid carrier `Ω` (`[Fintype Ω] [Nonempty Ω]`) with `Usable : Ω → Prop`** (`Census 1.1.1.13`, `1.1.1.14`, `4.2–4.6`) simultaneously supplying:
   - **`transfer` (`1.1.1.14`)**: `logWin a Q ≤ FAILURE + castQ biasFactor * castQ (gridMean X)` via `Physical` (`PM` / `PoolReadout`) + `freeData` (`FF`) on `Ω`;
   - **`count` (`1.1.1.13.1`)**: `(Fintype.card {ω // ¬ Usable ω} : ℚ) = lostMass F T * Fintype.card Ω`;
   - **`source` (`1.1.1.13.2`, `observation_count`)**: active tag/observation empirical count `≤ T.w b * Pr[= y | atomLaw (Q - 2) ...]` + `SuffixSource.suffix_bill`;
   - **`path` (`1.1.1.13.3`)**: `installedPath2752_gridData_pop` (`GridData` with `CM` common exterior fields `hΔ`, `hk`, `Place` on `G.T`, plus `eD`, `eM`, `eA`, `budget`, `hI_pop`, `hKb`, `hL_pop`).

On `astra-w22-nonce` (`90e738c019`), **two Lean layers already exist with zero `sorry`s**, and Risks **#4, #5, #6** sit precisely at their instantiation and coupling boundary:

- **Layer A — Abstract `ReaderMeasure*` engine (`ReaderMeasureFactory2752`, `ReaderMeasureMatch2752`, `ReaderMeasureJoint2752`, `ReaderMeasureLaw2752`)**:
  Already proves `Factory.placement : Direct.Placement f.direct`, `Factory.rows : LocalRows ...`, and `Factory.law` (`Represents ∧ CM ∧ common_mask ∧ FF`) *parametrically* in `f : Factory D coin V`, **but** (i) `ReaderMeasureFoot2752.Policy` currently uses *unfocused* `Owner.normalized` / `Owner.need` rather than Risk #2's focused `localHash E p x` / `localNeed`, and (ii) `Factory.direct.pad.book.space.Rows (Q - 6)` does **not** prove `PM` (`ColumnLaw` / `PoolReadout`) and is not the carrier consumed by the 211 `Uniform2752Nonce*` / `ReaderInstalled*` modules.
- **Layer B — Installed `Sampling.Template` / `SignedRow` engine (`SignLogInstalledGridColumn2752`, `SignLogInstalledGridCarrier2752`, `ReaderInstalled*`, `Uniform2752NonceReaderPopulation`)**:
  Already defines `Ω := (P.space (Q - 6)) = Carrier T a D P.aux (Q - 6)` (`P.flatten (Q - 6) : P.space (Q - 6) ≃ LocalPool (Rows T a D R) D (Q - 6) × P.spare`), proves `Template.fibres` (`FF`), `Template.realize` / `carrierTransfer` (`PM` + `count` + `transfer` given `ColumnLaw` / `Room`), and `SignedRow.readerPopulation`, **conditional on** connecting the forward measure `μ`, posterior kernel decoder + matching permutation `π`, transported ordinary table `tab u := (π u.val).2.2.1`, and `ColumnLaw`.

---

### 1. Risk #4 — `Factory` / Installed Gate & Forward Measure Producer (`1.1.1.11.7`, `4.1`, `1.1.1.13.3.8.10`)

1. **Forward pre-selector leaf law & `TagInputs` (`refine_mass`, `forwardLeaves`, `Census 1.1.1.11.1–3, 4.1`)**:
   ```lean
   theorem refine_mass {A B K : Type} [Fintype A] [Fintype B] [DecidableEq K]
       (w : A → ℚ) (p : A → B → ℚ) (key : A → K)
       (total : ∀ a, ∑ b, p a b = 1) (k : K) :
       (∑ a, ∑ b, if key a = k then w a * p a b else 0) =
         ∑ a, if key a = k then w a else 0

   def forwardLeaves (D : Finset Query) (hb : Bank.book ⊆ D) (C : LogRows.Calls D) :
       Σ (Z : Type) (_ : Fintype Z),
         Prep.Leaves (RawTable × Experiment.Seed D) Z

   theorem forwardLeaves_rep (D : Finset Query) (hb : Bank.book ⊆ D) (C : LogRows.Calls D) :
       (forwardLeaves D hb C).2.2.Represents (avgKeys nu (Experiment.original D))
   ```

2. **Transported-table `GenuineSource` & `Attached` gate on `Template.expanded` (`TransportedMember2752`, `Census 1.1.1.11.7, 1.1.1.13.3.8.10.4–5`)**:
   In `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed` (keeping `Member F T a D R` and `Carrier` unchanged while replacing direct reads of `u.val.2.2.1` by `tab : Member F T a D R → Tables D`):
   ```lean
   def sourceWith (rows : Member F T a D R → Row V)
       (tab : Member F T a D R → Tables D) :
       Sampling.GenuineSource F T a D R Empty V where
     recordAt u := (rows u).menu.ordinary (rows u).seed (extend D ∅ (tab u))
     seedAt u := (rows u).seed
     saltAt u := (rows u).salt
     tree u := (rows u).tree
     labels _ x := nomatch x.1

   theorem agreeWith (rows : Member F T a D R → Row V)
       (tab : Member F T a D R → Tables D) (u : Member F T a D R) :
       (fun q : D => ((sourceWith rows tab).recordAt u).Δ.bg q.val) = tab u

   theorem attachedWith (rows : Member F T a D R → Row V)
       (tab : Member F T a D R → Tables D)
       (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
       (u : Member F T a D R) (i j : Sampling.Half) :
       Attached (rows u).menu (rows u).seed (extend D ∅ (tab u)) (key i j)
         (((sourceWith rows tab).template sites).gate u i j)

   theorem expandedWith [Fintype R] (rows : Member F T a D R → Row V)
       (tab : Member F T a D R → Tables D)
       (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
       (n : ℕ) (back : LocalPool (Rows T a D R) D n → Sampling.Half → Sampling.Half → Tables D)
       (ω : {o // (((sourceWith rows tab).template sites).expanded n back).usable o})
       (i j : Sampling.Half) :
       let P := (sourceWith rows tab).template sites
       let t := (P.link n).symm ω
       Attached (rows t.1).menu (rows t.1).seed (extend D ∅ (tab t.1)) (key i j)
         ((P.expanded n back).gate ω i j)
   ```

---

### 2. Risk #5 — `LocalRows` / Focused Row Replacement & Common Usable Gate (`1.1.1.11.8`, `4.2`, `4.3`, `RowGate2752`, `FocusedOwner2752`)

1. **Focused `Policy` & `Replacement` matching Risk #2's `focusedCalls` (`Census 1.1.1.11.8, 1.1.1.13.3.8.10.1`)**:
   Replacing unfocused `Owner.need` in `ReaderMeasureFoot2752.Policy` by `Ready2752.LocalOwnerReplace.localNeed` (`f942b9657d`):
   ```lean
   def focusedCalls (E : P → Query → Prop) (R : MachineState → ℕ → Prop)
       (entry : P → Fin (newCT 0) → MachineState) (C : LogRows.Calls D) : LogRows.Calls D :=
     { C with ownerExitOne := fun p k z =>
         Measure.Owner.first R (Measure.Owner.extend p (LocalOwnerReplace.focus E p z)) (entry p k) }

   def focusedFoot (a : Measure.Policy D) (E : P → Query → Prop) (x : D → Ans) (d : D) : Prop :=
     a.extra d ∨ (∃ l n, l < 4 ∧ ∃ i j, LogRows.endpoint a.hb l n i j = d) ∨
     a.firstLayer x d ∨ (LogRows.top a.hb a.calls).need a.hb a.calls.ht2 x d ∨
     (LogRows.suffix a.hb a.calls).need a.hb a.calls.ht1 x d ∨
     (LogRows.branch a.hb a.calls).need a.hb a.calls.ht0 x d ∨
     (∃ p, LogRows.clearAt a.hb a.calls p x ∧
       LocalOwnerReplace.localNeed a.retry E p (a.entry p (LogRows.ownerCarry a.hb a.calls p x)) x d)

   theorem focused_replace (a : Measure.Policy D) (E : P → Query → Prop) (x y : D → Ans)
       (same : ∀ d, focusedFoot a E x d → x d = y d) :
       Measure.Replacement a.hb (focusedCalls E a.retry a.entry a.calls) x y
   ```

2. **Simultaneous common gate & usability record on `Template.expanded` (`RowGate2752` / `ReaderJointAssembly2752` §5, `Census 1.1.1.11.8, 4.2, 4.3, 9.1.1.2`)**:
   ```lean
   theorem Template.usable_record
       {J Z K V : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
       {T : Tags J Z} {a : Adversary SignerLog.sub.sizes} {D : Finset Query}
       {R : Type} [Fintype R] (P : Sampling.Template K V (Sampling.eligible F T a D R))
       (n : ℕ) (back : LocalPool (Rows T a D R) D n → Sampling.Half → Sampling.Half → Tables D)
       (full : ∀ k, usable (F k) → 0 < T.toLeaves.mass k → T.live k)
       (ω : {w // (P.expanded n back).usable w}) :
       let B := P.expanded n back
       let t := (P.link n).symm ω
       let u := t.1
       let k := T.key u.val.1.1
       0 < T.p u.val.1.1 ∧ usable (F k) ∧ T.live k ∧
       B.layer ω = P.layer u ∧ B.tree ω = P.tree u ∧
       B.labels ω = P.labels u ∧ B.suffix ω = t.2.2.2 ∧
       (∀ i j, (B.gate ω i j).Δ = B.layer ω ∧
         (B.gate ω i j).sk = key i j ∧
         (B.gate ω i j).fams = (P.gate u i j).fams ∧
         (B.gate ω i j).bg = (P.gate u i j).bg ∧
         B.gate ω i j = Sampling.fullGate (P.gate u i j)
           (Sampling.swapCells t.2.1 (P.decode i j u t.2.2.1).2).2)
   ```
   *(Together with `Template.fibres` (`FF`) and `count_product` in `SignLogInstalledGridCarrier2752`, this gives common exterior `Δ`, `fams`, `bg`, `tree`, `labels`, `suffix`, and `usable` across all columns `(i, j)` of `P.expanded (Q - 6) back` without assuming `Common.Rows ≃ P.space (Q - 6)`!)*

---

### 3. Risk #6 — `perm pi` / Posterior Kernel Decoder, Row Matching Permutation `π`, Transported `ColumnLaw`, and Joint Observation Count (`1.1.1.11.9`, `4.6`, `1.1.1.13.2.2.7`, `1.1.1.13.3.8.9`, `PoolTransport2752`)

1. **Exact rational posterior kernel decoder & base-preserving eligibility permutation `π` (`ReaderPoolLaw2752` §3)**:
   ```lean
   theorem decode_kernel {B H X : Type} [Fintype B] [Fintype H] [Fintype X]
       (K : B → H → X → ℚ)
       (nn : ∀ b h x, 0 ≤ K b h x) (one : ∀ b h, ∑ x, K b h x = 1) :
       ∃ N : ℕ, 0 < N ∧ ∃ dec : B → H → Fin N → X,
         ∀ b h x, (Fintype.card {s : Fin N // dec b h s = x} : ℚ) = N * K b h x

   theorem match_rows {E B : Type} [Fintype E] (base : E → B)
       (old fresh : E → Bool)
       (same : ∀ b l, Fintype.card {e : E // base e = b ∧ old e = l} =
         Fintype.card {e : E // base e = b ∧ fresh e = l}) :
       ∃ π : Equiv.Perm E, ∀ e, base (π e) = base e ∧ fresh (π e) = old e
   ```

2. **Unfiltered column count via overlay-swap involution & `prescribed_of_transport` (`PoolTransport2752` §1, `ReaderPoolLaw2752` §9)**:
   ```lean
   def liveCount {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
       (P : Sampling.Template K V live) (coins : E → Coins)
       (physical : Sampling.Half → Sampling.Half → E → Tables D)
       (i j : Sampling.Half) (c : Coins) (A : D → Prop) (y : Tables D) : ℕ :=
     Fintype.card {u : {e // live e} //
       coins u.val = c ∧ P.mask i j D u = A ∧ physical i j u.val = y}

   theorem columnOfCounts {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
       (P : Sampling.Template K V live) (coins : E → Coins)
       (original : E → Sampling.Half → Sampling.Half → Tables D)
       (physical : Sampling.Half → Sampling.Half → E → Tables D)
       (fixed : ∀ i j (u : {e // live e}) q, ¬ P.mask i j D u q →
         physical i j u.val q = P.fixedTable i j D u q)
       (allRows : ∀ i j c (y : Tables D),
         Fintype.card {e : E // (coins e, physical i j e) = (c, y)} =
         Fintype.card {e : E // (coins e, original e i j) = (c, y)})
       (stable : ∀ i j c A y z, liveCount P coins physical i j c A y ≤
         liveCount P coins physical i j c A (Sampling.overlay A y z)) :
       Nonempty (Sampling.ColumnLaw P coins original)

   theorem prescribed_of_transport {E K V : Type} [Fintype E] {live : E → Prop} {D : Finset Query}
       (P : Sampling.Template K V live) (coins : E → Coins)
       (original : E → Sampling.Half → Sampling.Half → Tables D)
       (sample : Sampling.Half → Sampling.Half → E → Tables D → Tables D)
       (law : ∀ i j c (y : Tables D),
         Fintype.card {w : E × Tables D // (coins w.1, sample i j w.1 w.2) = (c, y)} =
           Fintype.card {e : E // (coins e, original e i j) = (c, y)} * Fintype.card (Tables D))
       (move : {e // live e} ↪ E)
       (coin : ∀ u, coins (move u) = coins u.val)
       (aux : Sampling.Half → Sampling.Half → {e // live e} → Equiv.Perm (Tables D))
       (placed : ∀ i j u z, sample i j (move u) (aux i j u z) =
         Sampling.overlay (P.mask i j D u) (P.fixedTable i j D u) z) :
       P.prescribed coins original
   ```

3. **Transportedupper prescription stability & joint `(tag, obs)` empirical count on `Ω := P.space (Q - 6)` (`ReaderPoolLaw2752` §8, `ReaderSourceRows2752` §3)**:
   ```lean
   theorem upper_trace_fixed {r : RawTable} {h g : Hash}
       (same : ∀ q ∈ Program.queryList (mixed r h) (PlaceLayers.allTrees 0),
         ∀ k, PlaceLayers.cls q = some k → h q = g q) :
       Program.queryList (mixed r h) (PlaceLayers.allTrees 0) =
         Program.queryList (mixed r g) (PlaceLayers.allTrees 0) ∧
       UpperWalk.packet 0 (mixed r h) = UpperWalk.packet 0 (mixed r g)

   theorem extra_scan_fixed {r : RawTable} {h g : Hash}
       (same : ∀ q ∈ Program.queryList (mixed r h) (PlaceLayers.allTrees 0),
         ∀ k, PlaceLayers.cls q = some k → h q = g q)
       (held : ∀ q, keptScan r h q → h q = g q) :
       TopReplay.normalized r h = TopReplay.normalized r g ∧ keptScan r h = keptScan r g

   theorem observation_count (b : T.B) (y : ReaderAtom (Q - 2)) :
       castQ ((((univ.filter fun i : PairGrid Ω => tag i = some b).filter
         fun i => obs i = y).card : ℚ) /
         ((Fintype.card Ω : ℚ) * (2 ^ 128 * 2 ^ 128))) =
       castQ (T.w b) * Pr[= y | atomLaw (Q - 2)
         (gameAt F T Q zSlots hu b) (optionsAt F T Q zSlots b)]
   ```
