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

---

## Stage 2 — Cheapest Falsifying Checks & Verdicts

All Stage 2 falsification checks run in `0.281 s` (`8/8` checks PASS, zero Lean/Lake invocations) via [`tools/falsify_reader_risks_4_5_6.py`](../../tools/falsify_reader_risks_4_5_6.py), cross-checked against `ReaderMeasureProof2752.py` (`90e738c019`) and direct code audits of `SignLogInstalledGrid*`, `ReaderInstalled*`, and `Uniform2752Nonce*` on `90e738c019`.

### Summary Table of Verdicts & Traps Caught

| Check | Target Statement / Pitfall | Verdict | What the Falsifying Check Proved / Caught |
|---|---|---|---|
| `F4.1` | Unequal-lift `129`-bit ring fibers (`A₁₂₉ = Fin(131 · 2¹²¹)`), `refine_mass`, `forwardLeaves_rep`, Eq. (1), `lift_coordinate` | **HOLDS** (`31,250` joint states) | `2⁶⁴ = 131 · 140814840257324821 + 65` gives two distinct fiber sizes `b_hi = (q₆₄ + 1) · 2⁷¹` (`65 · 2¹²¹` labels) and `b_lo = q₆₄ · 2⁷¹` (`66 · 2¹²¹` labels); `(b(ℓ)/2²⁵⁶) · b(ℓ)⁻¹ = 2⁻²⁵⁶` telescopes identically across active lifts, adaptive `pk` complements (`ht3_ok` vs disabled `pk`), `Ψ_{Z(p)}` valid-quarter swaps, malformed quarter fixed cells, and frozen `y ≠ 0` bottom packets (`Pr[bg = h \| base = ρ] = M⁻⁶`). |
| `F4.2` | 512-bit query partition (`Coef`, `Salt`, `Bottom`) & `Ordinary.answers` / `placeT` | **HOLDS** (`6/6` edge packets) | High-bit spoof packets `1 + 2³⁰⁰` (`¬Coef`) and `2 + (sk ≪ 64) + 2⁴⁴⁸` (`¬Salt`) fall cleanly into background complement; `Bottom` packet with `row = 45, deg_field = 36, x = sk, y = 7 ≠ 0` satisfies `Gen sk` (excluded from `freeP`), and `Ordinary.answers` returns `O.Δ.bg q`, preserving `placeT … = T` everywhere when frozen outside `freeP`. |
| `F4.3` | **CRITICAL TRAP #1**: Untransported `u.val.2.2.1` in `ReaderInstalled*` / `Uniform2752Nonce*` vs `TransportedMember2752.sourceWith` | **NAIVE FALSE; `sourceWith` HOLDS** | In `Rows T a D R`, `eligible F T a D R e` depends only on the old ticket `e.1` (independent of `h = e.2.2.1`), whereas real usability `fresh e` depends on `h`. Naive `rows u := freshRows (π u)` without replacing `u.val.2.2.1` by `tab u := (π u.val).2.2.1` fails `agree` (`1/2` live members mismatch `bg`!) and falsifies `Uniform2752NoncePoolReadout.Room` if `u.val.2.2.1` is left untransported. Exact repo grep on `90e738c019` measured **16 files** (`5` `ReaderInstalled*` + `11` `Uniform2752Nonce*`, and `0` `SignLogInstalledGrid*` files) that read `u.val.2.2.1` directly; threading `tab u` restores `agreeWith`, `attachedWith`, `expandedWith`, and `Room` (`2 ≤ 2`). |
| `F5.1` | **CRITICAL TRAP #2**: Unfocused `ReaderMeasureFoot2752.Policy` (`Owner.need`) vs focused `focusedFoot` (`LocalOwnerReplace.localNeed`) | **UNFOCUSED FALSE; `focused_replace` HOLDS** | Changing a discarded non-`E(p)` leaf query (`q_out`, modeling Risk #2's `row=1, site=0, deg=7, ops=(1,0)` trap) alters unfocused `Owner.exitOne` (`False`), whereas under Risk #2's `focusedCalls` (`focus E p z` zeroes queries outside `E(p)`), `focusedFoot` omits `q_out` and `focused_replace` holds (`True`). |
| `F5.2` | **CRITICAL TRAP #3**: Bare `LocalPool` vs `Ω := P.space n` (`× P.spare`), `Template.usable_record`, `CM` vs `FF` suffix `d` | **`Ω := P.space n` HOLDS; BARE `LocalPool` & `FF`-WITH-`d` FALSE** | Confirmed `|P.spare| = 32 > 1` (`|Ω| = 1024 ≠ 32 = |LocalPool|`); verified `count` (`dead / |Ω| = 1/4 = lostMass`), `Template.usable_record`, and `CM` (retaining suffix `d` across columns). Confirmed conditioning `FF` on suffix `d` fails when `|Tp n| = 2 > 1` (support drops by `1/2`), whereas unconditioned-on-`d` `Template.fibres` (`FF`) gives exact uniform `(free_words, suffix)` fibers on every live exterior. |
| `F6.1` | Live-only ticket relabelling & pre-`raw_ev` frame conditioning vs `decode_kernel` + `match_rows` (`π`) | **LIVE-ONLY FALSE; `match_rows` HOLDS** (`180` rows, `N = 4`) | Confirmed live-only ticket relabelling gives `Pr[h = 0, live] = 1/4 ≠ 0`, and conditioning on frame tag *before* Eq. (1) tilts `Pr[h \| b]` to `0 ≠ 1/2`. After `Fresh.raw_ev` frame integration, Eq. (1) (`Pr[h \| b] = M⁻ᵈ`) and Eq. (2) (`Pr[L \| b] = u = 2/3`) hold across unequal-weight bases (`2/5, 3/5`), `decode_kernel` clears denominators (`N = 4`), `match_rows` produces an exact bijection `π : Equiv.Perm E` with `base (π e) = base e` and `fresh (π e) = old e`, and `NonceFreshCarrier2752.fresh_product` matches every `(b, h, x)` mass identically. |
| `F6.2` | `z ↦ overlay A y z` non-injectivity (`1.1.1.11.9`) vs joint swap involution `columnOfCounts` + `prescribed_of_transport` | **SINGLE-ARG FALSE (`4:1`); SWAP INVOLUTION HOLDS** (`512` pairs) | Confirmed `z ↦ overlay A y z` is `M^{\|D \setminus A\|} = 4`-to-`1` non-injective, whereas `(h', z) ↦ (overlay A h' z, overlay A z h')` is an exact involution on all `8 × 64 = 512` `(mask, h', z)` triples, proving `columnOfCounts` (`ColumnLaw`) and `prescribed_of_transport` (`P.prescribed` / `Room`) on an adaptive mask `A(h)` model. |
| `F6.3` | `observation_count` (`ReaderSourceRows2752` §3) & `ℕ` tape split `min 4 (Q - 2) + (Q - 6) = Q - 2` | **HOLDS** (`6,144` `PairGrid` triples) | Verified `min 4 (Q - 2) + (Q - 6) = Q - 2` in `ℕ` for all `Q ∈ {0..20} ∪ {380724}`, and verified exact rational equality `emp_count / (|Ω| · |Half|²) = T.w b · Pr[= y \| atomLaw (Q - 2) …]` across dead leaves, multi-leaf merged active tags (`T.w bA = 3/8`), and spare/column factors. |

### Route Tradeoff Measured on `90e738c019` (`PoolTransport` vs `NonceFreshCarrier`)

Our codebase grep on `90e738c019` measured the exact blast radius of the two candidate ways to connect the posterior decoder to the installed grid:

1. **Route A — `PoolTransport` (`match_rows` `π` + `tab u := (π u.val).2.2.1` + `prescribed_of_transport`, Recommended)**:
   - Keeps `Member F T a D R`, `Carrier`, `Tags.carrier_count`, `SignedRow.unusableMass`, `ReaderAllowance.inputs`, `Template.carrierTransfer`, and all `SignLogInstalledGrid*` modules **100% unchanged** (`0` edits across `SignLogInstalledGrid*` and `~200` `Uniform2752Nonce*` modules).
   - Only the **16 measured modules** (`5` `ReaderInstalled*`: `Source`, `Trace`, `Expanded`, `Compiled`, `RunGrid`; `11` `Uniform2752Nonce*`: `ColumnMenu`, `ExaminedSource`, `GateRanks`, `GrantMessages`, `LiveReplay`, `PreColumn`, `Recorded`, `SourceData`, `SupplierBlocks`, `UpperRows`, `VectorRanks`) read `u.val.2.2.1` directly and take `tab : Member F T a D R → Tables D` (defaulting to `tab u = u.val.2.2.1` so existing callers remain backwards-compatible, and instantiated at `tab u = (π u.val).2.2.1`).
2. **Route B — `NonceFreshCarrier2752` (`fresh_product`, replacing `eligible` on `Member`)**:
   - Eliminates `π` and `tab u`, **but** touches `40+` modules referencing `Member F T a D R` / `eligible F T a D R` / `ready F T a D P.aux n` and cannot reuse `Template.carrierTransfer` or `Assembly.bridge` unchanged (`NonceFreshCarrier2752.md:107–113`).

Hence **Route A (`PoolTransport` + `sourceWith`)** is strictly smaller, modular, and preserves every existing `SignLogInstalledGrid*` and `ReaderAllowance` theorem without signature breakage.
