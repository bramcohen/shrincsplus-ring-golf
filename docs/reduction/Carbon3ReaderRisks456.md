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
       LogRows.Replacement a.hb (focusedCalls E a.retry a.entry a.calls) x y

   theorem focusedFoot_same (a : Measure.Policy D) (E : P → Query → Prop) (x y : D → Ans)
       (same : ∀ d, focusedFoot a E x d → x d = y d) :
       focusedFoot a E x = focusedFoot a E y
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

---

## Stage 2 — Cheapest Falsifying Checks, Live Lean-Source Audits, & Verdicts

All Stage 2 falsification checks and live git-tree Lean audits against `90e738c019` (`astra-w22-nonce`) and `f942b9657d` (`LocalOwnerReplaceReady2752`) run in `2.494 s` (`8/8` checks PASS, zero Lean/Lake invocations) via [`tools/falsify_reader_risks_4_5_6.py`](../../tools/falsify_reader_risks_4_5_6.py), cross-checked against `ReaderMeasureProof2752.py` (`3/3` suites PASS in `13 s`).

### Summary Table of Verdicts & Traps Caught

| Check | Target Statement / Pitfall | Verdict | What the Falsifying / Lean-Reading Check Proved / Caught |
|---|---|---|---|
| `F4.1` | Unequal-lift `129`-bit ring fibers (`A₁₂₉ = Fin(131 · 2¹²¹)`), `refine_mass`, `forwardLeaves_rep`, Eq. (1), `lift_coordinate` | **HOLDS** (`31,250` joint states) | `2⁶⁴ = 131 · 140814840257324821 + 65` gives two distinct fiber sizes `b_hi = (q₆₄ + 1) · 2⁷¹` (`65 · 2¹²¹` labels) and `b_lo = q₆₄ · 2⁷¹` (`66 · 2¹²¹` labels); `(b(ℓ)/2²⁵⁶) · b(ℓ)⁻¹ = 2⁻²⁵⁶` telescopes identically across active lifts, adaptive `pk` complements, `Ψ_{Z(p)}` valid-quarter swaps, malformed quarter fixed cells, and frozen `y ≠ 0` bottom packets (`Pr[bg = h \| base = ρ] = M⁻⁶`). |
| `F4.2` | 512-bit query partition (`Coef`, `Salt`, `Bottom`) & `Ordinary.answers` / `placeT` | **HOLDS** (`6/6` edge packets) | High-bit spoof packets `1 + 2³⁰⁰` (`¬Coef`) and `2 + (sk ≪ 64) + 2⁴⁴⁸` (`¬Salt`) fall into background complement; `Bottom` packet with `row = 45, deg_field = 36, x = sk, y = 7 ≠ 0` satisfies `Gen sk` (excluded from `freeP`), and `Ordinary.answers` returns `O.Δ.bg q`, preserving `placeT … = T`. |
| `F4.3` | **CRITICAL TRAP #1**: Programmatic `git grep` of all `.val.2.2.1` readers & `Background` / `installedDraw` callers at `90e738c019` vs `sourceWith` | **NAIVE FALSE; `tab`-THREADING REPRODUCED (`18` READERS + `Scope` + `24` CALLERS)** | Programmatically runs `git grep '\.val\.2\.2\.1' 90e738c019 -- 'src/*.lean'`: finds **`20` matching files** = `3` non-`Member` digest files (`Alias29Digest`, `Uniform2754DrawDigest`, `Uniform2754DrawPDigest`) + **`17` literal `Member` `.val.2.2.1` files** (`4` `ReaderInstalled*`, **`ReaderPhysicalControlReplay2752`**, **`SignLogInstalledGridBackground2752`**, and `11` `Uniform2752Nonce*`), plus **`ReaderInstalledTrace2752`** (`(source rows)` / `attachedExpanded` = **`18` direct readers**) and **`SignLogInstalledGridScope2752`** (consuming `Background.agree` at line `71` = **`19` core files**, `102,334 B` `measured`), plus **`24` downstream `Uniform2752Nonce*` caller files** (`113,987 B` `measured`) calling `installedDraw` / `ordinaryHash` / `sourceRows`. Verifies leaving *any single one* of the `19` core files on `u.val.2.2.1` falsifies consistency against `tab u := (π u.val).2.2.1`. |
| `F5.1` | **CRITICAL TRAP #2**: Live Lean-source audit (`Uniform2752ReaderRowsLog`, `ReaderMeasure{Need,Descent,Foot}`, `LocalOwnerReplaceReady2752`) + 5-layer `focusedFoot` coverage & 7-way necessity falsifier (`4.2`) | **UNFOCUSED FALSE (`2,944` FAILURES); `focused_replace` & `focusedFoot_same` HOLD (`4,096/4,096` PAIRS, `7/7` ABLATIONS FALSIFIED)** | **(A) Live Lean audit**: verifies `ownerExitOne` is absent from `rec3, top, suffix, branch, Ut₀, Us₀, Ub₀, rec0` (appearing only in `Uo₀`), so `top/suffix/branch/clearAt/ownerCarry` on `focusedCalls` equal those on `a.calls` by `rfl`; verifies exact theorem headers in `ReaderMeasureNeed2752`, `ReaderMeasureDescent2752`, and `LocalOwnerReplaceReady2752`. **(B) Faithful 5-layer execution**: verifies `decisions x = decisions y` *and* `focusedFoot x = focusedFoot y` across all `4,096` `(x, y)` pairs (`endpoints`, `HT3`, `top/HT2`, `suffix/HT1`, `branch/HT0`, `clearAt`, `ownerCarry`, `localNeed`), and proves non-tautological necessity by exhibiting counterexamples whenever *any* of the 6 active disjuncts or vacuous cylinder-failure retention is dropped (`7/7`). |
| `F5.2` | **CRITICAL TRAP #3**: Bare `LocalPool` vs `Ω := P.space n` (`× P.spare`), `Template.usable_record`, `CM` vs `FF` suffix `d` | **`Ω := P.space n` HOLDS; BARE `LocalPool` & `FF`-WITH-`d` FALSE** | Confirmed `|P.spare| = 32 > 1` (`|Ω| = 1024 ≠ 32 = |LocalPool|`); verified `count` (`dead / |Ω| = 1/4 = lostMass`), `Template.usable_record`, and `CM` (retaining suffix `d` across columns). Confirmed conditioning `FF` on suffix `d` fails when `|Tp n| = 2 > 1`, whereas `Template.fibres` (`FF`) gives exact uniform `(free_words, suffix)` fibers on every live exterior. |
| `F6.1` | Live-only ticket relabelling & pre-`raw_ev` frame conditioning vs `decode_kernel` + `match_rows` (`π`) | **LIVE-ONLY FALSE; `match_rows` HOLDS** (`180` rows, `N = 4`) | Confirmed live-only ticket relabelling gives `Pr[h = 0, live] = 1/4 ≠ 0`, and conditioning on frame tag *before* Eq. (1) tilts `Pr[h \| b]` to `0 ≠ 1/2`. After `Fresh.raw_ev` frame integration, Eqs. (1)–(2) (`u = 2/3`) hold across unequal-weight bases (`2/5, 3/5`), `decode_kernel` clears denominators (`N = 4`), and `match_rows` produces `π : Equiv.Perm E` with `base (π e) = base e` and `fresh (π e) = old e`. |
| `F6.2` | `z ↦ overlay A y z` non-injectivity (`1.1.1.11.9`) vs joint swap involution `columnOfCounts` + `prescribed_of_transport` | **SINGLE-ARG FALSE (`4:1`); SWAP INVOLUTION HOLDS** (`512` pairs) | Confirmed `z ↦ overlay A y z` is `M^{\|D \setminus A\|} = 4`-to-`1` non-injective, whereas `(h', z) ↦ (overlay A h' z, overlay A z h')` is an exact involution on all `8 × 64 = 512` `(mask, h', z)` triples, proving `columnOfCounts` (`ColumnLaw`) and `prescribed_of_transport` (`P.prescribed` / `Room`) on an adaptive mask `A(h)` model. |
| `F6.3` | `observation_count` (`ReaderSourceRows2752` §3) & `ℕ` tape split `min 4 (Q - 2) + (Q - 6) = Q - 2` | **HOLDS** (`6,144` `PairGrid` triples) | Verified `min 4 (Q - 2) + (Q - 6) = Q - 2` in `ℕ` for all `Q ∈ {0..20} ∪ {380724}`, and verified exact rational equality `emp_count / (|Ω| · |Half|²) = T.w b · Pr[= y \| atomLaw (Q - 2) …]` across dead leaves, multi-leaf merged active tags (`T.w bA = 3/8`), and spare/column factors. |

### Route Tradeoff & Exact Blast Radius Measured on `90e738c019`

Programmatic git-tree audit (`F4.3` in `tools/falsify_reader_risks_4_5_6.py`) measured the exact files affected by `tab u := (π u.val).2.2.1`:

1. **Core `u.val.2.2.1` readers & `Background` consumer (`19` files, `102,334 B` `measured`)**:
   - **`17` literal `Member` `.val.2.2.1` files**: `ReaderInstalled{Source,Expanded,Compiled,RunGrid}2752`, `ReaderPhysicalControlReplay2752`, `SignLogInstalledGridBackground2752`, and `11` `Uniform2752Nonce*` files (`ColumnMenu`, `ExaminedSource`, `GateRanks`, `GrantMessages`, `LiveReplay`, `PreColumn`, `Recorded`, `SourceData`, `SupplierBlocks`, `UpperRows`, `VectorRanks`);
   - **`1` direct `(source rows)` / `attachedExpanded` wrapper**: `ReaderInstalledTrace2752` (giving `opus-b1`'s exact **`18` readers**);
   - **`1` direct `Background` consumer**: `SignLogInstalledGridScope2752` (`backgroundTransfer` at line `70`, consuming `Background.agree` via `G.room` at line `71`).
   - *(Note: the other `13` of `15` `SignLogInstalledGrid*` modules — including `Genuine`, `Column`, `Carrier`, `Count`, `Template`, `Draw`, `Mean`, `Pair`, `Pool`, `Capacity`, `Index`, `Assembly`, `Bridge` — do **not** read `u.val.2.2.1` or `Background` and remain `0`-edit!)*
2. **Downstream `Uniform2752Nonce*` caller cone (`24` files, `113,987 B` `measured`)**:
   - Call `installedDraw`, `ordinaryHash`, `sourceRows`, or `attachedExpanded` without spelling `.val.2.2.1`. By carrying `tab` in a 1-field typeclass `class MemberTab (M : Type) (D : Finset Query) where tab : M → Tables D` (**with no global default instance**, so uninstantiated sites fail to compile rather than silently reading `u.val.2.2.1`!), each of the `24` caller files needs only a single `[MemberTab (Member F T a D R) D]` binder in its top `variable` line (`0` proof-term edits!).
3. **Why Route A (`PoolTransport` + `MemberTab`) beats Route B (`NonceFreshCarrier2752`)**:
   - Preserves `Member F T a D R`, `Carrier`, `Tags.carrier_count`, `SignedRow.unusableMass`, `ReaderAllowance.inputs`, `Template.carrierTransfer`, and all `13` core `SignLogInstalledGrid*` carrier/count/transfer modules untouched, whereas changing `Member`'s eligibility predicate breaks `Template.carrierTransfer` and `Tags.carrier_count` (`NonceFreshCarrier2752.md:107–113`).

---

## Stage 3 — Concise Paper Argument and Minimal Lean Module Plan

### 1. Concise Paper Proof Closing Risks #4, #5, and #6 Together on `Ω := P.space (Q - 6)`

Fix `D := domain a Q` (`hb : Bank.book ⊆ D`, `Q = 380724 ≥ 6`) and the focused call family `C := paidFocusedCalls … : LogRows.Calls D` from Reader Risks #2–#3 (`bramcohen/carbon-3-reader-risks-2-3` @ `5305702e78`), with `F := LogRows.failure hb C`.

1. **Forward Pre-Selector Law & `TagInputs` (Risk #4 — `1.1.1.11.7`, `4.1`)**:
   - Construct the finite forward draw `μ` over `(ρ, z_pre)` (`ReaderMeasureProof2752` §3): sample `ρ ← ν`; sample upper tree & active/inactive focused owner traces with `129`-bit ring label weights `ν(ℓ) = b(ℓ)/2²⁵⁶` (`A₁₂₉ = Fin(131 · 2¹²¹)`, `b(ℓ) ∈ {(q₆₄ + 1) · 2⁷¹, q₆₄ · 2⁷¹}` where `2⁶⁴ = 131 · 140814840257324821 + 65`) followed by uniform fiber lifts `Fib(ℓ)` (`b(ℓ)⁻¹`); apply the `Q_p^valid`-restricted quarter-nonce involution `Ψ_{Z(p)}` (`Z(p) ∈ {0,1}` uniform, fixing malformed `.ringQuarter` buffers in `B_p \ Q_p^valid`); sample adaptive 3-stage `pk` words `{pkMerge, pkRepeat0, pkRepeat1}` (`2⁻²⁵⁶·³`) with `(|D_pk| - 3)`-cell uniform complement on HT3 success and full `|D_pk|`-cell uniform block when HT3 fails; sample genuine `y = 0` bottom seeds `q_bot` (`2⁻²⁵⁶`) while keeping `y ≠ 0` `Gen sk` bottom queries in the uniform background complement (frozen outside `freeP` so `Ordinary.answers` returns `Δ.bg q` and `placeT … = T` holds everywhere); and sample remaining uninspected cells uniformly.
   - Because `F = LogRows.failure hb C` depends only on the pre-lift coarse failure key `k = L.key z_pre` and every conditional fiber/involution/complement factor sums to `1` (`(b(ℓ)/2²⁵⁶) · b(ℓ)⁻¹ = 2⁻²⁵⁶`), `refine_mass` telescopes all forward decorations to `(ρ, h)` with exact product mass `ν(ρ) · (2⁻²⁵⁶)^{|D|}` (`forwardLeaves_rep : L.Represents (avgKeys nu (Experiment.original D))`). Feeding `(Z, L, forwardLeaves_rep, sel)` into `TagInputs` discharges `T`, `rep`, `hu`, and `full` (`cdb84ff76b`).

2. **Posterior Kernel Decoder, Base-Preserving `π`, and `MemberTab` / `sourceWith` Transport (Risks #4 & #6 — `1.1.1.11.7`, `1.1.1.11.9`, `1.1.1.13.3.8.10`)**:
   - Integrate the frame selector (`SF`) and options (`ST`) *before* conditioning on the active tag (`Fresh.raw_ev`), preserving the conditional background marginal
     $$\Pr[\text{bg} = h \mid \text{base} = (\rho, c)] = (2^{-256})^{|D|} \quad \text{(Eq. 1)}$$
     and constant per-base usability
     $$\Pr[\text{usable}(F(L.\text{key}(z))) \mid \text{base} = (\rho, c)] = u \quad \text{(Eq. 2)}$$
     matching the old-ticket eligibility fraction `u = ∑_{z : usable(F(T.key z))} T.p z`.
   - Apply `decode_kernel` to the rational posterior `K((\rho, c), h, x)`, clearing finite denominators into `Fin N` (`N > 0`), and set `R := Tp (min 4 (Q - 2)) × Fin N`.
   - On `E := Rows T a D R`, let `base e := (e.2.1, e.2.2.2.1)` (`(raw, coin)`), `old e := decide (eligible F T a D R e)`, and `fresh e := usable (F (T.key (sourceLeaf (dec e))))`. By Eqs. (1)–(2), `match_rows` yields `π : Equiv.Perm E` with `base (π e) = base e` and `fresh (π e) = old e`.
   - Instantiate `MemberTab` with `tab u := (π u.val).2.2.1` (`g u := extend D ∅ (tab u)`). Because `base (π u.val) = base u.val`, the tuple `(u.val.2.1.1, coinAt T a D R u.val, tab u, dec (π u.val))` equals the fresh tuple at `e = π u.val`. Threading `tab` across the `19` core files (including `SignLogInstalledGridBackground2752` / `Scope2752` and `ReaderPhysicalControlReplay2752`) and `24` downstream `Uniform2752Nonce*` section headers aligns `Background.agree` (fed by `agreeWith`), `TopReplay.normalized`, `MenuSource.build`, `rootCells`, `packetKey`, `SignedRow.prepare`, `controlReplay`, and `signingMatch` at `g u` while keeping `Member F T a D R` and `Carrier` unchanged.

3. **Exact Lean Proof That `focusedFoot` Covers Every Read (`4.2`), Plus `focusedFoot_same` and Swap-Involution `ColumnLaw` / `Room` (Risks #5 & #6 — `1.1.1.11.8`, `1.1.1.11.9`, `4.2`, `4.6`, `1.1.1.13.3.8.9`)**:
   - **Definitional (`rfl`) independence of upper layers from `ownerExitOne`**: In `Uniform2752ReaderRowsLog.lean` (`90e738c019`), `ownerExitOne` appears *only* in `Uo₀.exitOne` (line `73`); `rec3`, `top`, `suffix`, `branch`, `Ut₀`, `Us₀`, `Ub₀`, and `rec0` read only `C.ht3`, `C.ht2`, `C.ht1`, `C.ht0`. Hence for `C' := focusedCalls E a.retry a.entry a.calls = { a.calls with ownerExitOne := … }`, we have `top a.hb C' = top a.hb a.calls`, `suffix a.hb C' = suffix a.hb a.calls`, `branch a.hb C' = branch a.hb a.calls`, `clearAt a.hb C' = clearAt a.hb a.calls`, and `ownerCarry a.hb C' = ownerCarry a.hb a.calls` **all by `rfl`**.
   - **Layer-by-layer read coverage (`focused_replace`)**: Assume `same : ∀ d, focusedFoot a E x d → x d = y d`.
     1. *Endpoints (`tau`)*: Disjunct 2 (`∃ l < 4, ∃ n i j, endpoint a.hb l n i j = d`) retains every coordinate of `tau a.hb l n` for `l ∈ {0, 1, 2, 3}`, giving `h_end : ∀ l n, l < 4 → tau a.hb l n x = tau a.hb l n y`.
     2. *HT3 (`firstLayer` / `rec3`)*: Disjunct 3 retains `(a.calls.ht3 (tau a.hb 3 0 x)).need (fun k => x k.val) j` (`ReaderMeasureNeed2752.lean:16`). By `Cylinders.keep_need` (line `34`) and `Cylinders.Kept.together` (`ReaderMeasureSupport2752.lean:20`), there are two exhaustive cases:
        - If some `(r, o)` satisfies `success r o ∧ matchesBlock r x_ht3`, `need_iff` retains every `j` with `(r j).isSome = true`, so `matchesBlock r y_ht3` holds and `Together.same` (`ReaderMeasureCylinder2752.lean:21`) proves `rec3 a.hb C' x = rec3 a.hb C' y`.
        - If *no* `(r, o)` succeeds on `x_ht3`, `Cylinders.need` (`∀ r o, success r o → matchesBlock r v → …`) is **vacuously `True` on every `j : J_HT3 D`**, so Disjunct 3 retains the *entire* `J_HT3 D` block (`Together.inl`), again proving `rec3 a.hb C' x = rec3 a.hb C' y`!
     3. *`top` (`ht2`), `suffix` (`ht1`), and `branch` (`ht0`)*: Disjuncts 4, 5, and 6 retain `(s).need a.hb P_l x d` (`ReaderMeasureNeed2752.lean:47`) for `s ∈ {top, suffix, branch}`. By `Step.keep_need` (line `51`) and `Step.of_kept` (`ReaderMeasureSupport2752.lean:33`), `s.compatible a.hb P_l idx x y` holds at every index `idx`. Inducting top-down via `Step.preserve` (`ReaderMeasureCylinder2752.lean:45`):
        - At `top` (`d₂ : Fin 412`), `prev = rec3` agrees on `x, y` and `tau 2 d₂` agrees by `h_end`, so `(top).tag a.hb d₂ x = (top).tag a.hb d₂ y`. If `tag = none` (disabled), `Ut₀.W d₂ = False` and `(top).child d₂ = none` on both `x, y` with zero `J_HT2` reads. If `tag = some (d₂, t, c)`: on cylinder success, `Paid.separate` forces `Paid.zero = False` on both (`Paid.same_zero`, line `26`) and `Together.same` equates `(top).child d₂`; on cylinder non-success (including when `Paid.zero` holds!), `Cylinders.need` is vacuously `True` on *all* `j : (layoutDeep D).top.J d₂`, retaining the entire sub-block at `d₂` so `Ut₀.W d₂ x ↔ Ut₀.W d₂ y` and `(top).child d₂ x = (top).child d₂ y`!
        - `suffix` (`prev s₁ = (top).child s₁.2`) and `branch` (`prev b₀ = (suffix).child b₀.2`) follow identically by `Step.preserve`, yielding `Us₀.W s₁ x ↔ Us₀.W s₁ y`, `Ub₀.W b₀ x ↔ Ub₀.W b₀ y`, and `rec0 a.hb C' b₀ x = rec0 a.hb C' b₀ y`.
     4. *`clearAt` and `ownerCarry` (`0` extra queries needed)*: By `ReaderMeasureDescent2752.lean:24–28`, `clearAt` is `¬ Ub₀.W p.2 ∧ ¬ Us₀.W p.2.2 ∧ ¬ Ut₀.W p.2.2.2` and `ownerCarry` is `((rec0 p.2).map …).getD 0`. Both are completely determined by steps 1–3 (`Replacement.cleared`, `Replacement.carry`, lines `62–68`)!
     5. *Focused owner (`focusedCalls.ownerExitOne`)*: For `p` with `on : clearAt a.hb C' p x`, let `s_p := a.entry p (ownerCarry a.hb a.calls p x)`. By definition of `focusedCalls` and `localHash`, `C'.ownerExitOne p (ownerCarry … x) (fun j => z (block p j))` is `Owner.first a.retry (LocalOwnerReplace.localHash E p z) s_p`. Disjunct 7 + `same` supplies `∀ d, LocalOwnerReplace.localNeed a.retry E p s_p x d → x d = y d`, so `(LocalOwnerReplace.checked a.retry E p s_p x y …).1` (`f942b9657d:src/LocalOwnerReplaceReady2752.lean:37`) proves `C'.ownerExitOne … x ↔ C'.ownerExitOne … y`, completing all 6 fields of `LogRows.Replacement a.hb C' x y` (`focused_replace`)!
   - **One-sided foot symmetry (`focusedFoot_same : focusedFoot a E x = focusedFoot a E y`)**: From `r := focused_replace … same`, `h_end` + `Cylinders.need_same r.ht3` equates `firstLayer`; `Step.need_same` (`ReaderMeasureNeed2752.lean:56`) applied to `(top, suffix, branch)` with `tag` equalities from `r.{three, two, one}` and `r.{ht2, ht1, ht0}` equates Disjuncts 4–6; and `r.cleared p`, `r.carry p`, plus `(LocalOwnerReplace.checked …).2` (`localNeed … x = localNeed … y`) equates Disjunct 7!
   - **Swap-involution `ColumnLaw` and `Room`**: By `focused_replace`, `focusedFoot_same`, `upper_trace_fixed`, and `extra_scan_fixed`, overwriting `h'` on free coordinates `A = Q_fresh.mask i j D v` preserves `fresh`, `Q_fresh.mask`, and `Q_fresh.fixedTable` outside `A`. Pairing `(h', z) ↦ (overlay A h' z, overlay A z h')` (pointwise involutive!) preserves `liveCount`, so `columnOfCounts` gives `Sampling.ColumnLaw Q_fresh coins original`, and `prescribed_of_transport` (`move u := π u.val`, `aux := Equiv.refl _`) gives `P.prescribed` and `SignedRow.Room`.

4. **Simultaneous Common Gate `Template.usable_record` and Joint `(tag, obs)` Count on `Ω := P.space (Q - 6)` (Risks #5 & #6 — `4.2`, `4.3`, `1.1.1.13.2.2.7`)**:
   - On `Ω := P.space (Q - 6)` (`≃ LocalPool (Rows T a D R) D (Q - 6) × P.spare`), `SignedRow.unusableMass` gives `count`, `Template.fibres` gives `FF` (without conditioning on suffix `d`), and `Template.usable_record` gives simultaneous common exterior `(Δ, fams, bg, tree, labels, suffix, usable, T.live)` across all columns `(i, j)` (`CM`, retaining suffix `d`).
   - Defining `tag` and `obs` on `PairGrid Ω` from `dec (π u.val)` and concatenating `Tp (min 4 (Q - 2))` with `Tp (Q - 6)` (`min 4 (Q - 2) + (Q - 6) = Q - 2`), reindexing by `π` leaves the old ticket unrestricted while `Tables D × P.spare × Half × Half` cancels identically, proving `observation_count`.

---

### 2. Minimal Lean Module Plan (Measured Baselines & Estimated Cost Ranges)

| Step | New / Updated Module(s) | Closes Risk / Census Rows | Key Declarations | Source Bytes | Linux VM Check Time |
|---|---|---|---|---|---|
| `N1` | `src/ReaderForwardLeaves2752.lean` *(new)* | **#4** (`1.1.1.11.1–3`, `1.1.1.11.7`, `4.1`) | `refine_mass`, `forwardLeaves`, `forwardLeaves_rep`, `tagInputs2752` | `5,200–7,200 B` (`estimated`) | `8–16 s` (`estimated`) |
| `N2` | `src/ReaderFocusedFoot2752.lean` *(new)* | **#5** (`1.1.1.11.8`, `4.2`, `1.1.1.13.3.8.10.1`) | `focusedCalls`, `focusedFoot`, `focused_replace`, `focusedFoot_same`, `upper_trace_fixed`, `extra_scan_fixed` | `4,200–5,800 B` (`estimated`) | `6–12 s` (`estimated`) |
| `N3` | `src/ReaderKernelMatch2752.lean` *(new)* | **#6** (`1.1.1.11.9`, `1.1.1.13.3.8.9`) | `decode_kernel`, `match_rows`, `matchedPerm2752`, `matchedMemberTab2752` | `4,500–6,200 B` (`estimated`) | `6–12 s` (`estimated`) |
| `N4` | `src/SignLogInstalledGridTransport2752.lean` *(new)* | **#6** (`1.1.1.11.9`, `4.6`, `1.1.1.13.3.8.9`) | `liveCount`, `overlay_swap_involutive`, `columnOfCounts`, `prescribed_of_transport`, `matchedRoom2752` | `4,800–6,600 B` (`estimated`) | `8–15 s` (`estimated`) |
| `N5a` | `19` core `.val.2.2.1` / `Background` modules (`102,334 B` `measured`) + `24` `Uniform2752Nonce*` caller headers (`113,987 B` `measured`) | **#4** (`1.1.1.11.7`, `1.1.1.13.3.8.10.3–5`) | `class MemberTab` (no default instance!), `Background` / `backgroundTransfer` (`Background.agree` fed by `agreeWith`), `sourceWith`, `controlReplay` (`ReaderPhysicalControlReplay2752:74`), `[MemberTab …]` binders | `+3,400–6,200 B` delta (`estimated`: `+2,200–4,000 B` on `19` core + `+1,200–2,200 B` on `24` caller headers) | `95–185 s` rebuild across `43` files (`estimated`) |
| `N5b` | `src/ReaderInstalledTransport2752.lean` *(new)* | **#4** (`1.1.1.11.7`, `1.1.1.13.3.8.10.4–5`) | Dependent tuple transport `(raw, coin, tab u, dec (π u.val))` via `Eq.rec`, feeding `SignedRow.readerPopulation` | `3,600–4,800 B` (`estimated`) | `8–16 s` (`estimated`) |
| `N6` | `src/SignLogInstalledGridUsableRecord2752.lean` *(new)* | **#5** (`1.1.1.11.8`, `4.2`, `4.3`, `9.1.1.2`) | `Template.usable_record` on `P.space (Q - 6)` | `5,200–7,200 B` (`estimated`) | `10–18 s` (`estimated`) |
| `N7` | `src/ReaderSourceObservation2752.lean` *(new)* | **#6** (`1.1.1.13.2.2.7`, `ReaderInputs` bridge) | `observation_count` on `PairGrid (P.space (Q - 6))` + `SuffixSource.suffix_bill` + `ReaderInputs` assembly | `6,600–9,300 B` (`estimated`) | `12–22 s` (`estimated`) |

### 3. Cost & Saving Summary
- **New module count**: `+7` files (`estimated`, `N1, N2, N3, N4, N5b, N6, N7`; fits comfortably inside the `292`-file margin under the `1,000`-file cap).
- **Existing files modified**: `19` core files (`measured` via `F4.3` git grep: `17` literal `Member` `.val.2.2.1` files + `ReaderInstalledTrace2752` = `18` readers + `SignLogInstalledGridScope2752` = `19`, leaving the other `13` of `15` `SignLogInstalledGrid*` carrier/count/transfer modules `0`-edit) + `24` downstream `Uniform2752Nonce*` caller files receiving a 1-line `[MemberTab (Member F T a D R) D]` section binder (`measured` `24` files via `F4.3`).
- **Total net source-byte delta**: `+37,500–53,300 B` (`estimated`: `34,100–47,100 B` across `7` new modules + `3,400–6,200 B` across `19` core + `24` caller-header files).
- **Total incremental Linux VM check time**: `153–296 s` (`estimated`: `58–111 s` for `N1–N7` + `95–185 s` to rebuild the `43` `MemberTab`-threaded modules).
- **Dependency DAG (3 parallel waves)**:
  - **Wave 1 (parallel)**: `N1` (`ReaderForwardLeaves2752`), `N2` (`ReaderFocusedFoot2752`), `N3` (`ReaderKernelMatch2752`), `N6` (`SignLogInstalledGridUsableRecord2752`), and `N5a` (`MemberTab` threading).
  - **Wave 2 (parallel)**: `N4` (`SignLogInstalledGridTransport2752`, depends on `N2 + N3`) and `N5b` (`ReaderInstalledTransport2752`, depends on `N3 + N5a`).
  - **Wave 3**: `N7` (`ReaderSourceObservation2752`, depends on `N1 + N4 + N5b + N6` + Risk #3's `M5: ReaderPaidCylinder2752`).

### 4. Turnkey Neon Builder Checklist for `N2`, `N4`, and `N5a` (`neon-1`)

1. **`N2` (`localNeed` in `Policy` + `focusedFoot_same` — `src/ReaderFocusedFoot2752.lean`)**:
   - Import `ReaderMeasureFoot2752` and `LocalOwnerReplaceReady2752` (`f942b9657d`).
   - Prove `focused_replace` using: `h_end` from Disjunct 2; `(a.calls.ht3 …).keep_need` + `Cylinders.Kept.together` from Disjunct 3; `(Step.keep_need …)` + `Step.of_kept` on `top`, `suffix`, `branch` from Disjuncts 4–6 (`rfl`-identifying `top/suffix/branch/clearAt/ownerCarry` on `focusedCalls` with `a.calls`); and `(LocalOwnerReplace.checked a.retry E p _ x y …).1` from Disjunct 7.
   - Prove `focusedFoot_same` using `Cylinders.need_same r.ht3`, `Step.need_same` on `top/suffix/branch`, `r.cleared`, `r.carry`, and `(LocalOwnerReplace.checked …).2`.

2. **`N4` (Joint-Swap Involution in `columnOfCounts` — `src/SignLogInstalledGridTransport2752.lean`)**:
   - Define `swapOverlay (A : D → Prop) [DecidablePred A] (p : Tables D × Tables D) : Tables D × Tables D := (Sampling.overlay A p.1 p.2, Sampling.overlay A p.2 p.1)`.
   - Pointwise involution (`overlay_swap_involutive`): `by_cases hq : A q <;> simp [swapOverlay, Sampling.overlay, hq]`.
   - Combine `N2` (`focused_replace`, `focusedFoot_same`, `upper_trace_fixed`, `extra_scan_fixed`) with `swapOverlay` to prove `liveCount … y = liveCount … (overlay A y z)`, giving `columnOfCounts` (`ColumnLaw`) and `prescribed_of_transport` (`SignedRow.Room`).

3. **`N5a` (Complete Machine-Verified `19` Core + `24` Caller `MemberTab` Threading Manifest on `90e738c019`)**:
   - Define `class MemberTab (M : Type) (D : Finset Query) where tab : M → Tables D` in `SignLogInstalledGridBackground2752.lean` (**no global default instance**; instantiate `matchedMemberTab2752` at `(π u.val).2.2.1` in `N3`).
   - **Amend `SignLogInstalledGridBackground2752.lean` (`12,305 B`, lines `221–305`) & `SignLogInstalledGridScope2752.lean` (`4,347 B`, lines `70–91`)**:
     * In `SignLogInstalledGridBackground2752`: parameterize `Background` by `[MemberTab {e // eligible F T a D R e} D]` with `agree : ∀ u, (fun q : D => (recordAt u).Δ.bg q.val) = MemberTab.tab u` (line `223`, fed directly by `ReaderInstalledSource2752.agreeWith`!). For `Background.fixed` / `Background.changed` (lines `242, 270`, where `let y := MemberTab.tab u`), either parameterize `ordinaryWords` / `originalAt` at `π : Equiv.Perm (Rows T a D R)` (`raw_eq : (π e).2.1.1 = e.2.1.1` gives `(G.template …).fixedTable i j D u = originalAt T a D R σ sites (π u.val) i j`) or keep `Background.room` specialized to `(π := Equiv.refl _)` and add `backgroundTransferWith` in `SignLogInstalledGridScope2752:70` taking `(room : (G.template …).room (coinAt …) (originalAt …) N)` directly from `N4` (`prescribed_of_transport`) — since `eligible` on `u.val` ignores `e.2.2.1` while transported `Room` comes from `prescribed_of_transport`, not `ordinaryWords.stays`!
   - **Amend the `5` `ReaderInstalled*` + `1` `ReaderPhysical*` core modules (`34,206 B` measured)**:
     1. `src/ReaderInstalledSource2752.lean` (`4,328 B`, lines `63, 70, 72, 79, 92`): replace `u.val.2.2.1` / `t.1.val.2.2.1` by `MemberTab.tab u` / `MemberTab.tab t.1` (`agree` now proves `= MemberTab.tab u`, feeding `Background.agree`).
     2. `src/ReaderInstalledTrace2752.lean` (`3,952 B`, lines `47–52`): add `[MemberTab (Member F T a D R) D]` binder to `tracedExpanded`.
     3. `src/ReaderInstalledExpanded2752.lean` (`4,780 B`, lines `75, 103`): replace `u.val.2.2.1` by `MemberTab.tab u` in `prepare` and `signingMatch`.
     4. `src/ReaderInstalledCompiled2752.lean` (`6,696 B`, lines `68, 93, 95, 122`): replace `u.val.2.2.1` by `MemberTab.tab u` in `compiled`, `generated`, and `runMatch`.
     5. `src/ReaderInstalledRunGrid2752.lean` (`6,624 B`, line `76`): replace `u.val.2.2.1` by `MemberTab.tab u` in `gateFields`, add `[MemberTab …]` binder.
     6. **`src/ReaderPhysicalControlReplay2752.lean` (`7,826 B`, line `74`)**: replace `extend D ∅ t.val.2.2.1` by `extend D ∅ (MemberTab.tab t)` in `SignedRow.controlReplay` and add `[MemberTab (Member F T a D R) D]` to both `SignedRow` sections (`controlReplay`, `TraceData.live`).
   - **Amend the `11` literal `.val.2.2.1` `Uniform2752Nonce*` core modules (`51,476 B` measured)**:
     7. `src/Uniform2752NonceColumnMenu.lean` (`4,582 B`, lines `91, 106`): `(source t).build hb (MemberTab.tab t)`, `(source t).column hb (MemberTab.tab t)`.
     8. `src/Uniform2752NonceExaminedSource.lean` (`3,810 B`, lines `50, 70`): `let g := extend D ∅ (MemberTab.tab t)`.
     9. `src/Uniform2752NonceGateRanks.lean` (`5,632 B`, line `93`): `Attached … (extend D ∅ (MemberTab.tab t))`.
     10. `src/Uniform2752NonceGrantMessages.lean` (`4,221 B`, lines `51, 62`): `def ordinaryHash [MemberTab (Member F T a D R) D] (t : Member F T a D R) : Hash := extend D ∅ (MemberTab.tab t)`.
     11. `src/Uniform2752NonceLiveReplay.lean` (`3,940 B`, lines `53, 66`): `extend D ∅ (MemberTab.tab t)`.
     12. `src/Uniform2752NoncePreColumn.lean` (`5,086 B`, line `109`): `PreColumn … (MemberTab.tab t)`.
     13. `src/Uniform2752NonceRecorded.lean` (`4,818 B`, line `72`): `let h := extend D ∅ (MemberTab.tab t)`.
     14. `src/Uniform2752NonceSourceData.lean` (`4,584 B`, line `79`): `(source t).supplied hb (MemberTab.tab t)`.
     15. `src/Uniform2752NonceSupplierBlocks.lean` (`4,705 B`, line `87`): `Attached … (extend D ∅ (MemberTab.tab t))`.
     16. `src/Uniform2752NonceUpperRows.lean` (`4,283 B`, lines `55, 67`): `extend D ∅ (MemberTab.tab t)`.
     17. `src/Uniform2752NonceVectorRanks.lean` (`5,815 B`, lines `61, 90`): `extend D ∅ (MemberTab.tab t)`.
     *(Together with `SignLogInstalledGridBackground2752` [#18] and `SignLogInstalledGridScope2752` [#19], this accounts for all `19` core files = `102,334 B` measured!)*
   - **Add 1-line `[MemberTab (Member F T a … R) …]` section binder to the `24` downstream `Uniform2752Nonce*` caller modules (`113,987 B` measured, `0` body edits)**:
     `CacheGrid`, `CacheLocal`, `Counted`, `GrantCount`, `GrantSource`, `InactiveCount`, `LiveSource`, `Measured`, `PoolComplete`, `PoolCount`, `PoolFields`, `PoolRaw`, `PoolReadout`, `PoolScope`, `ReaderPopulation`, `ReturnPopulation`, `ReturnPrior`, `SignedPopulation`, `SourceCount`, `Supplier`, `TopInstalled`, `TopPopulation`, `VectorCount`, `VectorSource`.
