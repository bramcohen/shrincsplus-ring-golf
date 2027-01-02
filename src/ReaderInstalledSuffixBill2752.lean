import Uniform2752ReaderInputs2752
import Uniform2752NonceWinnerConcrete
import ReaderInstalledChargedAsks2752
import Uniform2752NonceCounted
import Uniform2752NonceLinkPool
import Uniform2752ReaderBill

/-! # Partial `RemainingReaderHypotheses` assembly wiring D2/D5/D6/D7 (`R.13.3`, `R.13.5`, `R.13.7`)

Assembles `RemainingReaderHypotheses a Q input sel proj S` from `ConcreteDirectSpec` by composing:
* **`R.13.4.4`**: the general spec takes `h_issued` as an input. For a winner
  population, `winnerIssuedInput` supplies it from `winnerSpecEvidence`.
  `winnerDirectSpec` also supplies direct agreement and ranks.
* **`R.13.5.1`** (`ReaderInstalledWalkGates2752`): unconditional `installedGridData`, `installedTf`,
  `hΔ`, `hgate`, `x1`, `hX`, `fits`, `hIL`, plus `release_of_pair` (`so`, `signal` via
  `VerifierRelease.release_pair`, audit D2).
* **`R.13.5.2`** (`ReaderInstalledLiveFees2752`): concrete 8-kind R6 classifier `r6Kind`/`r6Row`,
  unconditional `hD0`, `hM`, `hA`, `hJ`, `d0..j0`, `budget` (audit D6), and `eD`/`eM`/`eA` via
  `ReaderLiveFees2752.fibre_hits` + `eD_of`/`union_hits3` (audit D5).
* **`R.13.7`**: `hI_pop` via `SignedRow.countedPopulation`, per-`ω` `hKb` via `drawCharge_at` +
  `runCopy`, and `hL_pop` via `hL_pop_of_localPool` → `ReaderPopSuppliers2752.hL_pop_of_preExchange`
  (audit D7).

**Suffix inputs**
* D1 (`R.13.3`): `erun` suffix step coupling (`h_suffix_fee`, `h_suffix_hit`).
* The idle branch uses exact grid tag coverage and clamps the event to usable copies.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config erun signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation (gridTag gridObs)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp LiveKind liveJ liveH0 liveZ liveHu liveStar rowFee ind readerGamma readerGamma' Mid
    h2_2752 h3_2752)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease (Machine Installed)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

def usableEta {Ω : Type} (Us : Ω → Prop) (η : Ω → Half → Half → Prop)
    (ω : Ω) (a' s' : Half) : Prop :=
  Us ω ∧ η ω a' s'

theorem usableEta_eq_of_usable {Ω : Type} {Us : Ω → Prop}
    (η : Ω → Half → Half → Prop) (ω : {ω // Us ω}) (a' s' : Half) :
    usableEta Us η ω.1 a' s' = η ω.1 a' s' :=
  propext ⟨And.right, fun h => ⟨ω.2,h⟩⟩

/-- Fibre-hits partition and count data for `eD` or `eA` (`R.13.5.2` / `R.13.6.2`, audit D5). -/
structure FibreHitFamily {Ω : Type} [Fintype Ω] (H : Ω → Half → Half → ℚ)
    (event : Ω → Half → Half → Prop) : Type 1 where
  L : Type
  [finL : Fintype L]
  C : L → Type
  V_fib : L → Type
  [finC : ∀ l, Fintype (C l)]
  [finV : ∀ l, Fintype (V_fib l)]
  e : ∀ l, (Ω × Half × Half) ≃ C l × V_fib l
  test : L → Ω → Half → Half → Prop
  hit : L → Ω → Half → Half → Prop
  rate : L → ℚ
  hr0 : ∀ l, 0 ≤ rate l
  hH : ∀ ω a' s', H ω a' s' = ∑ l, rate l * ind (test l ω a' s')
  cover : ∀ ω a' s', event ω a' s' → ∃ l, test l ω a' s' ∧ hit l ω a' s'
  indep : ∀ l c v v',
    test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
    test l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1 ((e l).symm (c, v')).2.2
  count : ∀ l c v,
    test l ((e l).symm (c, v)).1 ((e l).symm (c, v)).2.1 ((e l).symm (c, v)).2.2 →
    (∑ v', ind (hit l ((e l).symm (c, v')).1 ((e l).symm (c, v')).2.1
      ((e l).symm (c, v')).2.2)) ≤ rate l * Fintype.card (V_fib l)

attribute [instance] FibreHitFamily.finL FibreHitFamily.finC FibreHitFamily.finV

/-- Fibre-hits partition and count data for `eM` (`R.13.5.2` / `R.13.6.2`, audit D5). -/
structure MiddleFibreFamily {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
    (B : Draw Ω Empty V (Q - 6) D) (Z : Ω → Half → Half → ℚ) : Type 1 where
  C : Fin (Q - 6) → Type
  V_fib : Fin (Q - 6) → Type
  [finC : ∀ i, Fintype (C i)]
  [finV : ∀ i, Fintype (V_fib i)]
  e : ∀ i, (Ω × Half × Half) ≃ C i × V_fib i
  test : Fin (Q - 6) → Ω → Half → Half → Prop
  hit : Fin (Q - 6) → Ω → Half → Half → Prop
  hr0 : 0 ≤ readerGamma
  hZ : ∀ ω a' s', Z ω a' s' = ∑ i : Fin (Q - 6), ind (test i ω a' s')
  hM_step : ∀ ω a' s' (i : Fin (Q - 6)),
    (∃ hu : B.usable ω, Mid (gridServiceP B.layer B.suffix ⟨ω, hu⟩) (B.tree ⟨ω, hu⟩)
      (B.labels ⟨ω, hu⟩) (B.gate ⟨ω, hu⟩ a' s').M (B.gate ⟨ω, hu⟩ a' s').hid i.val) →
    test i ω a' s' ∧ hit i ω a' s'
  indep : ∀ i c v v',
    test i ((e i).symm (c, v)).1 ((e i).symm (c, v)).2.1 ((e i).symm (c, v)).2.2 →
    test i ((e i).symm (c, v')).1 ((e i).symm (c, v')).2.1 ((e i).symm (c, v')).2.2
  count : ∀ i c v,
    test i ((e i).symm (c, v)).1 ((e i).symm (c, v)).2.1 ((e i).symm (c, v)).2.2 →
    (∑ v', ind (hit i ((e i).symm (c, v')).1 ((e i).symm (c, v')).2.1
      ((e i).symm (c, v')).2.2)) ≤ readerGamma * Fintype.card (V_fib i)

attribute [instance] MiddleFibreFamily.finC MiddleFibreFamily.finV

/-- Concrete premises feeding `remainingReaderHypotheses_of_spec`.
Every field is cited to its owning checklist leaf (`R.13.x`) or waiting `carbon-2` §4 item
(D1/D3/D4/D8). Audit defects D2, D5, D6, and D7 are proved from their named lemmas inside
`remainingReaderHypotheses_of_spec` rather than restated here. -/
structure ConcreteDirectSpec
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (low : 380724 ≤ Q) (hi : Q - 2 ≤ 2 ^ 127)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw)
    (proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B)
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)) : Type 1 where
  /-- `R.13.4.4`: `IssuedEvidence` supplied by `winnerEvidence` / `winnerSpecEvidence`
  (off legacy `routedRows`). -/
  h_issued :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)
  /-- `R.13.7` (Catch C3): `DirectAgreement`, `UpperRows`, and `RankEvidence` for `countedPopulation`. -/
  h_direct_agree :
    letI := S.memberTab
    DirectAgreement S.d (bank a Q) Q (sites a Q) S.back (trials a Q) S.readout
  upper_basis :
    letI := S.memberTab
    Physical.UpperBasis (PoolReadout.Basis a (Replicas S.rows Q (sites a Q)))
  h_upper_rows :
    letI := S.memberTab
    UpperRows S.rows Q (sites a Q) S.back (fun z => (S.readout.index z).1) upper_basis
  h_rank_ev :
    letI := S.memberTab
    RankEvidence S.rows Q (sites a Q) S.back (trials a Q)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
      PoolReadout.secret
      (directCache S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
        S.readout h_direct_agree)
  /-- `R.13.6.2` (audit D5): per-location `fibre_hits` / `union_hits` partitions & counts for
  `eD`, `eM`, `eA` on the concrete `r6Kind` classifier. -/
  famD :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    FibreHitFamily (LiveFees.installedH0 S.B GD)
      (fun ω _ _ => ∃ hu : S.B.usable ω, ∃ i < Q - 6,
        HitDQ (GD.Δ ⟨ω, hu⟩) (S.B.labels ⟨ω, hu⟩) (S.B.tree ⟨ω, hu⟩) (S.B.suffix ⟨ω, hu⟩)
          (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i)
  famM :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    MiddleFibreFamily S.B (LiveFees.installedZ S.B GD)
  famA :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    FibreHitFamily (LiveFees.installedHu S.B GD)
      (fun ω _ _ => ∃ hu : S.B.usable ω, ∃ i < Q - 6,
        HitUp (GD.Δ ⟨ω, hu⟩) (S.B.labels ⟨ω, hu⟩) (S.B.tree ⟨ω, hu⟩) (S.B.suffix ⟨ω, hu⟩)
          (GD.U ⟨ω, hu⟩) i)
  /-- `R.13.3` (audit D1, waiting on `carbon-2` §4): `erun` suffix fee/hit coupling. -/
  η_ev : S.P.space (Q - 6) → Half → Half → Prop
  L_ev : S.P.space (Q - 6) → Half → Half → Prop
  h_suffix_fee : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) (hu : S.B.usable i.1),
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
    let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
    let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
    let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
    let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
    let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    letI : Nonempty (Fin S.dk.N) := S.neFin
    let u := gridObs _ a D Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      rowFee (LiveFees.r6Row S.B GD ⟨i.1, hu⟩) (Q - 6) ≤ s.rateSum g u
  h_suffix_hit : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))),
    let D := domain a Q
    let hb := bank a Q
    let C := paidBase hb input
    let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
    let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
    let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
    let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
    let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
    let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    letI : Nonempty (Fin S.dk.N) := S.neFin
    let u := gridObs _ a D Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      η_ev i.1 i.2.1 i.2.2 → s.marked g u
  /-- `R.13.5.1` (`5.8.1–4`, audit D2): `Machine` + `Installed` witness fed into
  `VerifierRelease.release_pair` (discharging `xsA`, `yA`, `so`, `signal`). -/
  h_machine : ∀ (ω : {ω // S.B.usable ω}) a' s',
    letI := S.memberTab
    let w := runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')
    let pg := machinePrograms images2752
    let h := gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s'
    let p := gridServiceP S.B.layer S.B.suffix ω
    let t := S.B.tree ω
    let x := S.B.labels ω
    w.Keep →
      ¬ IGen (key a' s') p t x (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s' j) →
      (∀ i ≤ Q - 6, real pg (key a' s') h p t i = Run p t x i) →
      ¬ (w.I ∨ L_ev ω.1 a' s') → ¬ η_ev ω.1 a' s' →
      let es := (Run p t x (Q - 6)).1.2
      ∃ (xs : List Answer) (y : Answer), ∃ m pk, ∃ (d : Decoded h m), ∃ need log g r T,
        Machine pg (key a' s') h m pk d es need log ∧
        Nonempty (Installed pg (key a' s') h m d es need point2752 xs y (η_ev ω.1 a' s') g r T)
  /-- `R.13.7` (`5.1`, audit D7): pre-exchange `Nonterm`/`PairEv` 256-bit target-count data fed
  into `ReaderPopSuppliers2752.hL_pop_of_preExchange` to prove `hL_pop`. -/
  UsE : Rows (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T
    a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N) × Tables (domain a Q) → Prop
  hUsE : ∀ e d, S.B.usable (e.1, e.2, d) → UsE e
  hL_off : ∀ ω a' s', ¬ S.B.usable ω → ¬ L_ev ω a' s'
  Nonterm : {e // UsE e} → Half → Half → Fin (Q - 6) → Tp (Q - 6) → Prop
  PairEv : {e // UsE e} → Half → Half → Fin (Q - 6) → Fin (Q - 6) → Tp (Q - 6) → Prop
  hcovL : ∀ (e : {e // UsE e}) a' s' d, L_ev (e.1.1, e.1.2, d) a' s' →
    (∃ i, Nonterm e a' s' i d) ∨ ∃ v u : Fin (Q - 6), v < u ∧ PairEv e a' s' v u d
  hntL : ∀ (e : {e // UsE e}) a' s' (i : Fin (Q - 6)),
    (∑ d : Tp (Q - 6), ind (Nonterm e a' s' i d)) ≤ floorQ ^ 2 * (Fintype.card (Tp (Q - 6)) : ℚ)
  hpairL : ∀ (e : {e // UsE e}) a' s' (v u : Fin (Q - 6)), v < u →
    (∑ d : Tp (Q - 6), ind (PairEv e a' s' v u d)) ≤
      floorQ ^ 2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp (Q - 6)) : ℚ)

/-- The physical installed fee is bounded by the number of charged packets. -/
theorem installed_rowFee_le_chargedCount
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (ω : {ω // S.B.usable ω}) :
    letI := S.memberTab
    let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
    rowFee (LiveFees.r6Row S.B GD ω) (Q - 6) ≤
      ((LiveFees.chargedAsks S.B GD ω).card : ℚ) * floorQ := by
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  change rowFee (LiveFees.r6Row S.B GD ω) (Q - 6) ≤
    ((LiveFees.chargedAsks S.B GD ω).card : ℚ) * floorQ
  apply LiveFees.rowFee_le_chargedCount S.B GD ω
  intro q mem
  rcases WalkGates.installed_upper_low S.rows Q (sites a Q) S.back ω q mem with h | h <;> omega

/-- Assembles `RemainingReaderHypotheses a Q input sel proj S` from `ConcreteDirectSpec`, genuinely
proving D2 (`release_pair`), D5 (`fibre_hits`/`eD_of`), D6 (concrete `r6Kind`/`r6Row`, `hJ`,
`budget`), and D7 (`hL_pop_of_preExchange`). The suffix comparison and visible-hit inputs are still supplied by the caller. -/
def remainingReaderHypotheses_of_spec
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    {S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)}
    (spec : ConcreteDirectSpec a Q low hi input sel proj S) :
    RemainingReaderHypotheses a Q input sel proj S :=
  letI := S.memberTab
  let GD := WalkGates.installedGridData S.rows Q (sites a Q) S.back
  let Tf := WalkGates.installedTf S.rows Q (sites a Q) S.back
  let hΔ : GD.Δ = S.B.layer := WalkGates.installedGridData_Δ S.rows Q (sites a Q) S.back
  let hgate : GD.gate Tf = S.B.gate := WalkGates.installedGridData_gate S.rows Q (sites a Q) S.back
  let issuedEv : IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q) := spec.h_issued
  let relChoice : ∀ (ω : {ω // S.B.usable ω}) (a' s' : Half),
      ∃ b : List Answer × Answer,
        StepsOff (machinePrograms images2752) (key a' s')
          (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
          (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω)
          (fun _ => 1) (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Keep
          (gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
          (IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6))
          False ((runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).I ∨ spec.L_ev ω.1 a' s')
          False (spec.η_ev ω.1 a' s') point2752 b.1 b.2 (Q - 6) ∧
        ((runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Keep →
          ¬ IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
          (¬ ∃ j < Q - 6, gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s' j) →
          (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
              (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
              (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) i =
            Run (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) →
          Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752 b.1 b.2 →
          spec.η_ev ω.1 a' s') :=
    fun ω a' s' => WalkGates.release_of_pair (machinePrograms images2752) (key a' s')
      (gridDestP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
      (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6)
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Keep
      (IGen (key a' s') (gridServiceP S.B.layer S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6))
      ((runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).I ∨ spec.L_ev ω.1 a' s')
      (spec.η_ev ω.1 a' s')
      (gridIEP S.B.layer S.B.suffix S.B.tree S.B.labels S.B.gate ω a' s')
      (spec.h_machine ω a' s')
  let π := Physical.projection PoolReadout.split PoolReadout.identity PoolReadout.shuffle
    PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
    (Physical.compute PoolReadout.secret)
  let Kc := Population.places π (marked π (clearIssue (runTrial S.rows Q (sites a Q) S.back (trials a Q))))
  let ev := directCache S.d (bank a Q) Q (sites a Q) S.back (trials a Q)
    S.readout spec.h_direct_agree
  let loc := cacheOfSupplier S.rows Q (sites a Q) S.back (trials a Q)
    (fun z => (S.readout.index z).1) spec.upper_basis (bank a Q) spec.h_upper_rows ev
  let grid := cacheGrid S.rows Q (sites a Q) S.back (trials a Q)
    (fun z => (S.readout.index z).1) (bank a Q) (messages a Q)
    (directScan S.d (bank a Q) Q (sites a Q) S.back)
    (Physical.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index)
    PoolReadout.secret S.readout.destinationAt S.readout.secretAt S.readout.commonCoins
    loc issuedEv
  let copies := runCopy S.B (fun z => (S.readout.index z).1)
    (Physical.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
      PoolReadout.seed (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index)
    (bank a Q) (Physical.compute PoolReadout.secret)
    (runTrial S.rows Q (sites a Q) S.back (trials a Q)) grid
  { fee := LiveFees.installedFee S.B GD
    η := usableEta S.B.usable spec.η_ev
    idle := fun i hnone => by
      have hnu : ¬ S.B.usable i.1 := S.unusable_of_idle i hnone
      have hη0 : ind (usableEta S.B.usable spec.η_ev i.1 i.2.1 i.2.2) = 0 := by
        unfold ind
        rw [if_neg (fun h => hnu h.1)]
      unfold LiveFees.installedFee
      rw [dif_neg hnu, hη0, add_zero]
    hfee := fun b₀ b i htag => by
      have hu : S.B.usable i.1 := by
        by_contra hnu
        have hnone := S.idle_of_unusable i hnu
        rw [hnone] at htag
        cases htag
      unfold LiveFees.installedFee
      rw [dif_pos hu]
      have hcost := spec.h_suffix_fee b₀ b i hu htag
      exact (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr hcost)).trans
        (ReaderCharge.cast_sum_le _ univ)
    hη := fun b₀ b i htag hηi => spec.h_suffix_hit b₀ b i htag hηi.2
    GD := GD
    Tf := Tf
    hΔ := hΔ
    hgate := hgate
    Keep := fun o a' s' => (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, a', s')).Keep
    I := fun o a' s' => (runTrial S.rows Q (sites a Q) S.back (trials a Q) (o, a', s')).I
    L := spec.L_ev
    y := 0
    Active := fun ω a' s' i =>
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Active i
    hAct := fun _ _ _ _ h => h
    issued := issuedEv
    Fits := fun ω a' s' i =>
      (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Fits i
    xsA := fun ω a' s' => (relChoice ω a' s').choose.1
    yA := fun ω a' s' => (relChoice ω a' s').choose.2
    D0 := LiveFees.installedD0 S.B GD
    M := LiveFees.installedM S.B
    A := LiveFees.installedA S.B GD
    H0 := LiveFees.installedH0 S.B GD
    Z := LiveFees.installedZ S.B GD
    Hu := LiveFees.installedHu S.B GD
    Kc := Kc
    star := LiveFees.installedStar S.B
    Jx := LiveFees.installedJx S.B GD
    x1 := WalkGates.installedScore_le_one S.rows Q (sites a Q) S.back
    hX := WalkGates.installedScore_le_keep S.rows Q (sites a Q) S.back (trials a Q)
    fits := WalkGates.installedFits S.rows Q (sites a Q) S.back (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back)
    hIL := WalkGates.installedHIL S.rows Q (sites a Q) S.back (trials a Q) (bank a Q)
      (directScan S.d (bank a Q) Q (sites a Q) S.back)
    so := fun ω a' s' => by
      rw [hΔ, hgate]
      simpa only [usableEta_eq_of_usable spec.η_ev ω a' s'] using
        (relChoice ω a' s').choose_spec.1
    signal := fun ω a' s' => by
      rw [hΔ, hgate]
      simpa only [usableEta_eq_of_usable spec.η_ev ω a' s'] using
        (relChoice ω a' s').choose_spec.2
    hD0 := LiveFees.installed_hD0 S.B GD
    hM := LiveFees.installed_hM S.B GD Tf hΔ hgate
    hA := LiveFees.installed_hA S.B GD
    hJ := LiveFees.installed_hJ S.B GD
    d0 := LiveFees.installed_d0 S.B GD
    m0 := LiveFees.installed_m0 S.B
    a0 := LiveFees.installed_a0 S.B GD
    z0 := LiveFees.installed_z0 S.B GD
    j0 := LiveFees.installed_j0 S.B GD
    eD := LiveFees.eD_of_fibre_hits S.B GD spec.famD.C spec.famD.V_fib spec.famD.e
      spec.famD.test spec.famD.hit spec.famD.rate spec.famD.hr0 spec.famD.hH
      spec.famD.cover spec.famD.indep spec.famD.count
    eM := LiveFees.eM_of_fibre_hits S.B GD spec.famM.C spec.famM.V_fib spec.famM.e
      spec.famM.test spec.famM.hit spec.famM.hr0 spec.famM.hZ spec.famM.hM_step
      spec.famM.indep spec.famM.count
    eA := LiveFees.eA_of_fibre_hits S.B GD spec.famA.C spec.famA.V_fib spec.famA.e
      spec.famA.test spec.famA.hit spec.famA.rate spec.famA.hr0 spec.famA.hH
      spec.famA.cover spec.famA.indep spec.famA.count
    budget := LiveFees.installed_budget S.B GD hΔ
    hI_pop := (countedPopulation S.rows Q (sites a Q) S.back (trials a Q)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw S.readout.index (bank a Q)
      (messages a Q) (directScan S.d (bank a Q) Q (sites a Q) S.back)
      PoolReadout.secret S.readout.destinationAt S.readout.secretAt S.readout.commonCoins
      spec.upper_basis spec.h_upper_rows ev spec.h_rank_ev issuedEv
      (lostMass (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))))
        (tagInputs2752 (domain a Q)
          (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
          (paidBase (bank a Q) input) sel).T)
      S.count).1
    hKb := fun ω => WalkGates.drawCharge_at S.B π
      (clearIssue (runTrial S.rows Q (sites a Q) S.back (trials a Q))) copies ω
    hL_pop := WalkGates.hL_pop_of_localPool (by omega) S.B.usable spec.UsE spec.L_ev
      spec.hUsE spec.hL_off spec.Nonterm spec.PairEv spec.hcovL spec.hntL spec.hpairL }

section WinnerInputs
variable
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {low : 380724 ≤ Q} {hi : Q - 2 ≤ 2 ^ 127}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (f : OwnerInputs (Member (ConcretePopulationSpec.F a Q input)
      (ConcretePopulationSpec.tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)

/-- R.13.4.4 on the installed winner population, before constructing the direct spec. -/
theorem winnerIssuedInput :
    let V := S.winnerSpec f ordered
    letI := V.memberTab
    IssuedEvidence V.rows Q (sites a Q) V.back (trials a Q) :=
  (S.winnerSpecEvidence f ordered).1

variable
    (upper_basis :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      Physical.UpperBasis (PoolReadout.Basis a (Replicas V.rows Q (sites a Q))))
    (h_upper_rows :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      UpperRows V.rows Q (sites a Q) V.back (fun z => (V.readout.index z).1) upper_basis)
    (famD :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      FibreHitFamily (LiveFees.installedH0 V.B GD)
        (fun ω _ _ => ∃ hu : V.B.usable ω, ∃ i < Q - 6,
          HitDQ (GD.Δ ⟨ω, hu⟩) (V.B.labels ⟨ω, hu⟩) (V.B.tree ⟨ω, hu⟩) (V.B.suffix ⟨ω, hu⟩)
            (GD.Q ⟨ω, hu⟩) (GD.zavail ⟨ω, hu⟩) i))
    (famM :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      MiddleFibreFamily V.B (LiveFees.installedZ V.B GD))
    (famA :
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      FibreHitFamily (LiveFees.installedHu V.B GD)
        (fun ω _ _ => ∃ hu : V.B.usable ω, ∃ i < Q - 6,
          HitUp (GD.Δ ⟨ω, hu⟩) (V.B.labels ⟨ω, hu⟩) (V.B.tree ⟨ω, hu⟩) (V.B.suffix ⟨ω, hu⟩)
            (GD.U ⟨ω, hu⟩) i))
    (η_ev : (S.winnerSpec f ordered).P.space (Q - 6) → Half → Half → Prop)
    (L_ev : (S.winnerSpec f ordered).P.space (Q - 6) → Half → Half → Prop)
    (h_suffix_fee : ∀ b₀ b (i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6)))
        (hu : (S.winnerSpec f ordered).B.usable i.1),
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let GD := WalkGates.installedGridData V.rows Q (sites a Q) V.back
      let D := domain a Q
      let hb := bank a Q
      let C := paidBase hb input
      let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
      let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
      let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
      let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
      let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
      let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
      let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ a D Q (Fin V.dk.N) V.P V.obsHead i
      gridTag _ a D Q (Fin V.dk.N) V.P V.tagRow i = some b →
        rowFee (LiveFees.r6Row V.B GD ⟨i.1, hu⟩) (Q - 6) ≤ s.rateSum g u)
    (h_suffix_hit : ∀ b₀ b (i : ReaderCharge.PairGrid ((S.winnerSpec f ordered).P.space (Q - 6))),
      let V := S.winnerSpec f ordered
      let D := domain a Q
      let hb := bank a Q
      let C := paidBase hb input
      let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
      let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
      let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
      let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
      let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
      let F := productFail (L2752 D) (W2752 Ut Us Ub Uo)
      let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
      let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
      letI : Nonempty (Fin V.dk.N) := V.neFin
      let u := gridObs _ a D Q (Fin V.dk.N) V.P V.obsHead i
      gridTag _ a D Q (Fin V.dk.N) V.P V.tagRow i = some b →
        η_ev i.1 i.2.1 i.2.2 → s.marked g u)
    (h_machine : ∀ (ω : {ω // (S.winnerSpec f ordered).B.usable ω}) a' s',
      let V := S.winnerSpec f ordered
      letI := V.memberTab
      let w := runTrial V.rows Q (sites a Q) V.back (trials a Q) (ω.1, a', s')
      let pg := machinePrograms images2752
      let h := gridDestP V.B.layer V.B.suffix V.B.tree V.B.labels V.B.gate ω a' s'
      let p := gridServiceP V.B.layer V.B.suffix ω
      let t := V.B.tree ω
      let x := V.B.labels ω
      w.Keep →
        ¬ IGen (key a' s') p t x (Q - 6) →
        (¬ ∃ j < Q - 6, gridIEP V.B.layer V.B.suffix V.B.tree V.B.labels V.B.gate ω a' s' j) →
        (∀ i ≤ Q - 6, real pg (key a' s') h p t i = Run p t x i) →
        ¬ (w.I ∨ L_ev ω.1 a' s') → ¬ η_ev ω.1 a' s' →
        let es := (Run p t x (Q - 6)).1.2
        ∃ (xs : List Answer) (y : Answer), ∃ m pk, ∃ (d : Decoded h m), ∃ need log g r T,
          Machine pg (key a' s') h m pk d es need log ∧
          Nonempty (Installed pg (key a' s') h m d es need point2752 xs y (η_ev ω.1 a' s') g r T))
    (UsE : Rows (tagInputs2752 (domain a Q)
        (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
        (paidBase (bank a Q) input) sel).T
      a (domain a Q) (Tp (min 4 (Q - 2)) × Fin S.dk.N) × Tables (domain a Q) → Prop)
    (hUsE : ∀ e d, (S.winnerSpec f ordered).B.usable (e.1, e.2, d) → UsE e)
    (hL_off : ∀ ω a' s', ¬ (S.winnerSpec f ordered).B.usable ω → ¬ L_ev ω a' s')
    (Nonterm : {e // UsE e} → Half → Half → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (PairEv : {e // UsE e} → Half → Half → Fin (Q - 6) → Fin (Q - 6) → Tp (Q - 6) → Prop)
    (hcovL : ∀ (e : {e // UsE e}) a' s' d, L_ev (e.1.1, e.1.2, d) a' s' →
      (∃ i, Nonterm e a' s' i d) ∨ ∃ v u : Fin (Q - 6), v < u ∧ PairEv e a' s' v u d)
    (hntL : ∀ (e : {e // UsE e}) a' s' (i : Fin (Q - 6)),
      (∑ d : Tp (Q - 6), ind (Nonterm e a' s' i d)) ≤ floorQ ^ 2 * (Fintype.card (Tp (Q - 6)) : ℚ))
    (hpairL : ∀ (e : {e // UsE e}) a' s' (v u : Fin (Q - 6)), v < u →
      (∑ d : Tp (Q - 6), ind (PairEv e a' s' v u d)) ≤
        floorQ ^ 2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp (Q - 6)) : ℚ))

/-- R.13.ASM supplies issued evidence, agreement and ranks on a single winner
population. Upper rows, the three fee families, suffix, machine and local
pool obligations remain explicit inputs. -/
def winnerDirectSpec :
    ConcreteDirectSpec a Q low hi input sel proj (S.winnerSpec f ordered) :=
    { h_issued := winnerIssuedInput (proj := proj) S f ordered
      h_direct_agree := (S.winnerSpecEvidence f ordered).2
      upper_basis := upper_basis
      h_upper_rows := h_upper_rows
      h_rank_ev := S.winnerSpecRanks f ordered
      famD := famD
      famM := famM
      famA := famA
      η_ev := η_ev
      L_ev := L_ev
      h_suffix_fee := h_suffix_fee
      h_suffix_hit := h_suffix_hit
      h_machine := h_machine
      UsE := UsE
      hUsE := hUsE
      hL_off := hL_off
      Nonterm := Nonterm
      PairEv := PairEv
      hcovL := hcovL
      hntL := hntL
      hpairL := hpairL }

/-- Keep the original reader entry point on exactly the same population. -/
def remainingReaderHypotheses_of_winner :
    RemainingReaderHypotheses a Q input sel proj (S.winnerSpec f ordered) :=
  remainingReaderHypotheses_of_spec
    (winnerDirectSpec (low := low) (hi := hi) (proj := proj)
      S f ordered upper_basis h_upper_rows famD famM famA η_ev L_ev
      h_suffix_fee h_suffix_hit h_machine UsE hUsE hL_off
      Nonterm PairEv hcovL hntL hpairL)

/-- Obtain both upper fields from the release condition on this readout.
All other unsupplied fields are shared with winnerDirectSpec. -/
def winnerDirectSpecOfRelease
    (rel : let V := S.winnerSpec f ordered
           letI := V.memberTab
           ReleaseOnBase V.d (bank a Q) Q (sites a Q) V.back V.readout) :
    ConcreteDirectSpec a Q low hi input sel proj (S.winnerSpec f ordered) :=
  let V := S.winnerSpec f ordered
  letI := V.memberTab
  letI : Nonempty (Fin S.dk.N) := S.neFin
  let upper := (upperRows_iff_release V.d (bank a Q) Q (sites a Q)
    V.back V.readout).mpr rel
  winnerDirectSpec (low := low) (hi := hi) (proj := proj)
    S f ordered (Classical.choose upper) (Classical.choose_spec upper)
    famD famM famA η_ev L_ev h_suffix_fee h_suffix_hit
    h_machine UsE hUsE hL_off Nonterm PairEv hcovL hntL hpairL

/-- Supply the direct input used by certificate bounds from release on the winner
readout and local paths on exactly its usable exteriors. -/
def winnerDirectSpecOfPaths
    (rel : let V := S.winnerSpec f ordered
           letI := V.memberTab
           ReleaseOnBase V.d (bank a Q) Q (sites a Q) V.back V.readout)
    (paths : LinkReadout.Paths (S.winnerSpec f ordered).B.usable L_ev) :
    ConcreteDirectSpec a Q low hi input sel proj (S.winnerSpec f ordered) :=
  winnerDirectSpecOfRelease (low := low) (hi := hi) (proj := proj)
    S f ordered famD famM famA η_ev L_ev h_suffix_fee h_suffix_hit
    h_machine (LinkReadout.Exterior (S.winnerSpec f ordered).B.usable)
    (fun _ d hu => ⟨d, hu⟩) hL_off
    (fun e i j => (paths e i j).nonterm) (fun e i j => (paths e i j).pairEvent)
    (fun e i j => (paths e i j).cover)
    (fun e i j => (paths e i j).nonterm_bound) (fun e i j => (paths e i j).pair_bound)
    rel

/-- Assemble the reader on the same winner population. Release, the installed
paths, and the remaining fee, tag and machine inputs are still hypotheses. -/
def remainingReaderHypotheses_of_winnerPaths
    (rel : let V := S.winnerSpec f ordered
           letI := V.memberTab
           ReleaseOnBase V.d (bank a Q) Q (sites a Q) V.back V.readout)
    (paths : LinkReadout.Paths (S.winnerSpec f ordered).B.usable L_ev) :
    RemainingReaderHypotheses a Q input sel proj (S.winnerSpec f ordered) :=
  remainingReaderHypotheses_of_spec
    (winnerDirectSpecOfPaths (low := low) (hi := hi) (proj := proj)
      S f ordered famD famM famA η_ev L_ev h_suffix_fee h_suffix_hit
      h_machine hL_off rel paths)

end WinnerInputs

#print axioms usableEta_eq_of_usable
#print axioms installed_rowFee_le_chargedCount
#print axioms winnerIssuedInput
#print axioms winnerDirectSpec
#print axioms winnerDirectSpecOfRelease
#print axioms winnerDirectSpecOfPaths
#print axioms remainingReaderHypotheses_of_spec
#print axioms remainingReaderHypotheses_of_winner
#print axioms remainingReaderHypotheses_of_winnerPaths
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
