import Uniform2752ReaderTagSupport
import Uniform2752ReaderSource
import Uniform2752ReaderPanels
import Uniform2752ReaderGrid
import ReaderGridPPop2752
import Uniform2752ReaderLogAssembly

/-!
# Partial assembly of `ReaderInputs` (`T`, `rep`, `hu`, `full`, `bounds`)

Wires the four straightforward Reader pieces on `bramcohen/int3-final-assembly`:

- **#9 `live`/`usable` coverage** (`TagInputs.T`, `TagInputs.rep`, `TagInputs.hu`, `TagInputs.full`):
  discharged via `Leaves.tags`, `Leaves.hu`, and `Leaves.full` (`Uniform2752ReaderTagSupport`),
  leaving only the leaf law `L`, selector `sel`, and `L.Represents` (ranks **#4 Factory**, **#5 LocalRows**).
- **#11 `OnDraw` step-agreement reduction** (`not_diff_of_agree_step`):
  reduces `lastWriter` (`¬ Diff ... (Run ... i)`) to one-step agreement `real ... (i + 1) = Run ... (i + 1)`
  via `walk_step`, leaving only step agreement on active sign steps (rank **#1 ReturnAgreement**).
- **#10 `ReleaseJoint` union bound** (`release_joint_bound`):
  discharges indicator-sum domination for any usable release event covered by a joint bad event.
- **#7 `source_counts` + `GridBounds` partial assembly** (`BoundsOpenHypotheses.bounds`):
  discharges `GridBounds.source` via `source_counts` + `panels_service` (eliminating `service` and `Calm`
  obligations) and `GridBounds.path` via `installedPath2752_gridData_pop` + `not_diff_of_agree_step`.
  Every remaining field of `BoundsOpenHypotheses` is named and linked to its open risk rank (**#1–#6**).
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Reuse.Mask
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Channel (states)
open Uniform2754.Compiler (Raw real follow walk_step)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp ind GridData gridServiceP gridDestP gridIEP key Run IsSign Diff
   IGen ILaunch StepsOff HitDQ HitMid HitUp J readerGamma readerGamma'
   installedPath2752_gridData_pop)
open Short2755.Windows (floorQ)
open Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

/-! ## #9: `live`/`usable` coverage (`ReaderInputs.T`, `rep`, `hu`, `full`) -/

/-- Open inputs for the tag law (ranks **#4 Factory** and **#5 LocalRows**).
`hu` and `full` are discharged automatically by `Leaves.tags`. -/
structure TagInputs
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)) : Type 1 where
  /-- Rank #4/#5: finite leaf index of the physical tag law. -/
  Z : Type
  [fZ : Fintype Z]
  /-- Rank #4/#5: leaf mass law over `RawTable × Experiment.Seed D`. -/
  L : Leaves (RawTable × Experiment.Seed D) Z
  /-- Rank #4/#5: normalized selector draw on positive usable leaves. -/
  sel : L.LiveLeaf (fun k => usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) → Draw
  /-- Rank #4/#5: leaf representation of `avgKeys nu (Experiment.original D)`. -/
  rep : L.Represents (avgKeys nu (Experiment.original D))

attribute [instance] TagInputs.fZ

section TagSection
variable {D : Finset ShrincsGolf.Query}
  {Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))}
  {Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))}
  {Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))}
  {Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)}

/-- Exact `ReaderInputs.T` built via `Leaves.tags`. -/
def TagInputs.T (g : TagInputs D Ut Us Ub Uo) :
    Tags (RawTable × Experiment.Seed D) g.Z :=
  g.L.tags (fun k => usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) g.sel

/-- Exact `ReaderInputs.rep`. -/
theorem TagInputs.rep_tags (g : TagInputs D Ut Us Ub Uo) :
    g.T.Represents (avgKeys nu (Experiment.original D)) :=
  g.rep

/-- Exact `ReaderInputs.hu` (#9 discharged: `live → usable`). -/
theorem TagInputs.hu (g : TagInputs D Ut Us Ub Uo) :
    ∀ k, g.T.live k → usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) :=
  g.L.hu (fun k => usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) g.sel

/-- Exact `ReaderInputs.full` (#9 discharged: `usable ∧ 0 < mass → live`). -/
theorem TagInputs.full (g : TagInputs D Ut Us Ub Uo) :
    ∀ k, usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k) →
      0 < g.T.mass k → g.T.live k :=
  g.L.full (fun k => usable (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) g.sel

end TagSection

/-! ## #11 (`OnDraw` step reduction) and #10 (`ReleaseJoint` indicator domination) -/

/-- **#11 (`OnDraw` / `agree_step_iff`):** one-step agreement of `real` and `Run` from a common
state `i` rules out `Diff` at `Run p t x i`. -/
theorem not_diff_of_agree_step {sz : ShrincsGolf.Sizes} {K : Type}
    {pg : _root_.Alias29.Contest.Programs sz} {sk : ShrincsGolf.SecretKey} {h : ShrincsGolf.Hash}
    {p : Uniform2754.Compiler.Service sz (K × Coord)}
    {t : Raw sz Bool} {x : K × Coord → Label} {i : ℕ}
    (same : real pg sk h p t i = Run p t x i)
    (next : real pg sk h p t (i + 1) = Run p t x (i + 1)) :
    ¬ Diff pg sk h p t x (Run p t x i) := by
  unfold Diff
  intro d
  apply d
  unfold real at next
  rw [walk_step] at next
  change follow pg sk h p (real pg sk h p t i) = (p.machine t).step x (Run p t x i) at next
  rwa [same] at next

/-- **#10 (`ReleaseJoint`):** if a per-cell release event `Rel` implies `Bad` on usable rows,
the usable release indicator sum is bounded by the `Bad` indicator sum. -/
theorem release_joint_bound {Ω : Type} [Fintype Ω] (Us : Ω → Prop)
    (Rel Bad : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (cov : ∀ (ω : {ω // Us ω}) a s, Rel ω.1 a s → Bad ω.1 a s) :
    (∑ ω : {ω // Us ω}, ∑ a : Fin (2^128), ∑ s : Fin (2^128), ind (Rel ω.1 a s)) ≤
      ∑ ω : {ω // Us ω}, ∑ a : Fin (2^128), ∑ s : Fin (2^128), ind (Bad ω.1 a s) := by
  refine sum_le_sum fun ω _ => sum_le_sum fun a _ => sum_le_sum fun s _ => ?_
  unfold ind
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (cov ω a s h1) h2
  · norm_num
  · exact le_rfl

/-! ## #7 (`source_counts`) + `GridBounds` partial assembly -/

/-- Remaining open hypotheses (ranks **#1–#6** only) for `ReaderInputs.bounds` at one `(a, Q, b₀)`.
`hu`, `full` (#9), `panels_service` (1.1.1.12), `source_counts` (#7), and `lastWriter` from step
agreement (#11) are wired inside `BoundsOpenHypotheses.bounds`. -/
structure BoundsOpenHypotheses
    (a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D))
    (tg : TagInputs D Ut Us Ub Uo) (leaf : tg.T.B → ReaderLeaf) (b₀ : tg.T.B)
    (Ω : Type) [Fintype Ω] [Nonempty Ω]
    (Usable : Ω → Prop) (X fee : PairValues Ω)
    (η : Ω → Fin (2^128) → Fin (2^128) → Prop) : Type 1 where
  /-- Rank #4/#5 (Factory / LocalRows): unusable exterior count equals `lostMass * |Ω|`. -/
  count : (Fintype.card {ω // ¬ Usable ω} : ℚ) =
    lostMass (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T * Fintype.card Ω
  /-- Rank #4/#6 (Factory / perm pi): tag assignment on the paired grid. -/
  tag : PairGrid Ω → Option tg.T.B
  /-- Rank #4/#5 (Factory / LocalRows): reader atom observation on the paired grid. -/
  obs : PairGrid Ω → ReaderAtom (Q - 2)
  /-- Rank #4/#5 (Factory / LocalRows): idle tags (`tag = none`) pay zero fee and trigger no `η`. -/
  idle : ∀ i, tag i = none → fee i.1 i.2.1 i.2.2 + ind (η i.1 i.2.1 i.2.2) = 0
  /-- Rank #4/#5 (Factory / LocalRows): active tag payment is bounded by the panel's `s.bill`. -/
  localPay : ∀ b i, tag i = some b →
    castQ (fee i.1 i.2.1 i.2.2 + ind (η i.1 i.2.1 i.2.2)) ≤
      ((panels D tg.T leaf b).tag (machinePrograms images2752) a (Q - 2)).bill
        (gameAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T Q
          (slots tg.T a Q (panels D tg.T leaf) b₀) tg.hu b) (obs i)
  /-- Rank #4/#6 (Factory + perm pi): empirical `(tag, obs)` count bounded by `T.w b * atomLaw`. -/
  atomCount : ∀ b y,
    castQ ((((univ.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℚ) /
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) ≤
    castQ (tg.T.w b) * Pr[= y | atomLaw (Q - 2)
      (gameAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T Q
        (slots tg.T a Q (panels D tg.T leaf) b₀) tg.hu b)
      (optionsAt (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T Q
        (slots tg.T a Q (panels D tg.T leaf) b₀) b)]
  /-- Rank #4/#5 (Factory / LocalRows): `GridData` placement carrier on usable exteriors. -/
  V : Type
  GD : GridData images2752.sizes Empty V {ω // Usable ω}
  Tf : {ω // Usable ω} → Fin (2^128) → Fin (2^128) → ShrincsGolf.Query → BitVec 256
  dω : {ω // Usable ω} → Tp (Q - 6)
  tω : {ω // Usable ω} → Raw images2752.sizes Bool
  xω : {ω // Usable ω} → Empty × Coord → Label
  Keep : Ω → Fin (2^128) → Fin (2^128) → Prop
  I : Ω → Fin (2^128) → Fin (2^128) → Prop
  L : Ω → Fin (2^128) → Fin (2^128) → Prop
  y : _root_.Alias29.U2754.Digest.Answer
  Active : {ω // Usable ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop
  Fits : {ω // Usable ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop
  xsA : {ω // Usable ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer
  yA : {ω // Usable ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer
  D0 : Ω → Fin (2^128) → Fin (2^128) → ℚ
  M : Ω → Fin (2^128) → Fin (2^128) → ℚ
  A : Ω → Fin (2^128) → Fin (2^128) → ℚ
  H0 : Ω → Fin (2^128) → Fin (2^128) → ℚ
  Z : Ω → Fin (2^128) → Fin (2^128) → ℚ
  Hu : Ω → Fin (2^128) → Fin (2^128) → ℚ
  Kc : Ω → Fin (2^128) → Fin (2^128) → ℚ
  star : Ω → Fin (2^128) → Fin (2^128) → ℚ
  Jx : Ω → ℚ
  /-- Rank #4/#5: `X ≤ 1` everywhere and `X ≤ 1_Keep` on usable rows. -/
  x1 : ∀ ω a s, X ω a s ≤ 1
  hX : ∀ (ω : {ω // Usable ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s)
  /-- Rank #1 (`ReturnAgreement` + #11 `OnDraw` wiring): active sign steps preserve walk agreement
  to `i + 1` (discharges `lastWriter` via `not_diff_of_agree_step`). -/
  agreeStep : ∀ (ω : {ω // Usable ω}) a s, Keep ω.1 a s →
    ¬ IGen (key a s) (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a s j) →
    ∀ i < Q - 6,
      real (machinePrograms images2752) (key a s) (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a s)
          (gridServiceP GD.Δ dω ω) (tω ω) i =
        Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i →
      IsSign (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i → Active ω a s i →
      real (machinePrograms images2752) (key a s) (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a s)
          (gridServiceP GD.Δ dω ω) (tω ω) (i + 1) =
        Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (i + 1)
  /-- Rank #1/#4 (ReturnAgreement / Factory): sign steps satisfy `Fits` and launch hits `I`. -/
  fits : ∀ (ω : {ω // Usable ω}) a s, Keep ω.1 a s →
    ¬ IGen (key a s) (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a s j) →
    ∀ i < Q - 6, IsSign (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i → Fits ω a s i
  hIL : ∀ (ω : {ω // Usable ω}) a s, ILaunch (machinePrograms images2752) (key a s)
    (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a s) (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6)
    (gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a s) (Active ω a s) (Fits ω a s) → I ω.1 a s
  /-- Rank #4/#5 (Factory / LocalRows): step-off and scan signal witnesses. -/
  so : ∀ (ω : {ω // Usable ω}) a s, StepsOff (machinePrograms images2752) (key a s)
    (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a s) (gridServiceP GD.Δ dω ω) (tω ω) (xω ω)
    (fun _ => 1) (Keep ω.1 a s) (gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a s)
    (IGen (key a s) (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6)) False
    (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) point2752 (xsA ω a s) (yA ω a s) (Q - 6)
  signal : ∀ (ω : {ω // Usable ω}) a s, Keep ω.1 a s →
    ¬ IGen (key a s) (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a s j) →
    (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a s)
        (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a s) (gridServiceP GD.Δ dω ω) (tω ω) i =
      Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i) →
    Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752 (xsA ω a s) (yA ω a s) →
    η ω.1 a s
  /-- Rank #4/#5 (Factory / LocalRows): hit indicators, fee budget, and population residuals. -/
  hD0 : ∀ (ω : {ω // Usable ω}) a s,
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (xω ω) (tω ω) (dω ω) (GD.Q ω) (GD.zavail ω) i) ≤ D0 ω.1 a s
  hM : ∀ (ω : {ω // Usable ω}) a s,
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (xω ω) (tω ω) (dω ω) (GD.M ω) (GD.hid ω) i) ≤ M ω.1 a s
  hA : ∀ (ω : {ω // Usable ω}) a s,
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (xω ω) (tω ω) (dω ω) (GD.U ω) i) ≤ A ω.1 a s
  hJ : ∀ ω : {ω // Usable ω},
    (J (states (xω ω) (gridServiceP GD.Δ dω ω) (tω ω) (Q - 6)) : ℚ) ≤ Jx ω.1
  d0 : ∀ ω a s, 0 ≤ D0 ω a s
  m0 : ∀ ω a s, 0 ≤ M ω a s
  a0 : ∀ ω a s, 0 ≤ A ω a s
  z0 : ∀ ω a s, 0 ≤ Z ω a s
  j0 : ∀ ω, 0 ≤ Jx ω
  eD : (∑ ω, ∑ a, ∑ s, D0 ω a s) ≤ ∑ ω, ∑ a, ∑ s, H0 ω a s
  eM : (∑ ω, ∑ a, ∑ s, M ω a s) ≤ readerGamma * ∑ ω, ∑ a, ∑ s, Z ω a s
  eA : (∑ ω, ∑ a, ∑ s, A ω a s) ≤ ∑ ω, ∑ a, ∑ s, Hu ω a s
  budget : ∀ ω a s, floorQ * Jx ω + H0 ω a s + readerGamma' * Z ω a s +
    Hu ω a s + floorQ * star ω a s ≤ fee ω a s
  /-- Rank #4/#6 (Factory + perm pi): launch residual and collision residual bounds. -/
  hI_pop : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
    ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
      119808 * floorQ * ∑ ω, ∑ a, ∑ s, Kc ω a s
  hKb : ∀ ω, 119808 * (∑ a, ∑ s, Kc ω a s) ≤ (∑ a, ∑ s, star ω a s) +
    119808 * (∑ a, ∑ s, M ω a s) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ Usable ω)
  hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
    ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * (Q - 6 : ℕ) * floorQ^2)

/-- Partial assembly of `ReaderInputs.bounds` at the exact `FinalAssembly2752` type,
discharging #7 (`source_counts`), #9 (`hu`/`full`), #11 (`not_diff_of_agree_step`), and
1.1.1.12 (`panels_service`). -/
theorem BoundsOpenHypotheses.bounds
    {a : ShrincsGolf.Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
    {D : Finset ShrincsGolf.Query}
    {Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))}
    {Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))}
    {Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))}
    {Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)}
    {tg : TagInputs D Ut Us Ub Uo} {leaf : tg.T.B → ReaderLeaf} {b₀ : tg.T.B}
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {Usable : Ω → Prop} {X fee : PairValues Ω}
    {η : Ω → Fin (2^128) → Fin (2^128) → Prop}
    (h : BoundsOpenHypotheses a Q D Ut Us Ub Uo tg leaf b₀ Ω Usable X fee η) :
    GridBounds (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T Q
      (slots tg.T a Q (panels D tg.T leaf) b₀) tg.hu Usable X fee η where
  count := h.count
  source := by
    refine source_counts (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T Q
      (slots tg.T a Q (panels D tg.T leaf) b₀) tg.hu
      h.tag h.obs (fun ω a' s' => fee ω a' s' + ind (η ω a' s')) h.idle ?_ h.atomCount
    intro b
    obtain ⟨s, hs, _, calm⟩ := panels_service D tg.T leaf a Q b₀ b
    refine ⟨s, hs, calm, fun i hi => ?_⟩
    have hseq : s = (panels D tg.T leaf b).tag (machinePrograms images2752) a (Q - 2) :=
      Option.some.inj hs.symm
    rw [hseq]
    exact h.localPay b i hi
  path := by
    exact installedPath2752_gridData_pop Usable (Q - 6) (machinePrograms images2752)
      X h.x1 h.GD h.Tf h.dω h.tω h.xω h.Keep h.I h.L η point2752 h.y h.Active h.Fits
      h.xsA h.yA h.D0 h.M h.A h.H0 h.Z h.Hu fee h.Kc h.star h.Jx
      (lostMass (productFail (L2752 D) (W2752 Ut Us Ub Uo)) tg.T)
      h.hX
      (fun ω a' s' hk hg hie i hi same sign act =>
        not_diff_of_agree_step same (h.agreeStep ω a' s' hk hg hie i hi same sign act))
      h.fits h.hIL h.so h.signal h.hD0 h.hM h.hA h.hJ h.d0 h.m0 h.a0 h.z0 h.j0
      h.eD h.eM h.eA h.budget h.count h.hI_pop h.hKb h.hL_pop

#print axioms TagInputs.rep_tags
#print axioms TagInputs.hu
#print axioms TagInputs.full
#print axioms not_diff_of_agree_step
#print axioms release_joint_bound
#print axioms BoundsOpenHypotheses.bounds

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
