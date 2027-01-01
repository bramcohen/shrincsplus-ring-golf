import Uniform2752NoncePaidBase
import Uniform2752ReaderAgreeStep2752
import ReaderForwardLeaves2752
import ReaderFocusedFoot2752
import ReaderKernelMatch2752
import SignLogInstalledGridTransport2752
import ReaderInstalledTransport2752
import SignLogInstalledGridUsableRecord2752
import ReaderSourceObservation2752
import ReaderConcretePopulation2752
import Uniform2752NonceVisibleDesk
import Uniform2752NonceJointBids

/-! # Unified Reader assembly (`Uniform2752ReaderInputs2752`)

Wires together every discharged hypothesis of `Uniform2752ReaderPartialAssembly2752`
and `Uniform2752ReaderLogAssembly.physicalReader` from:
* `reader-calls` (`M1–M5`): `paidFocusedCalls`, `reader_ft`, `reader_fs`, `reader_fb`, `reader_fo`
  (unconditional `UpperFacts` and `OwnerFacts` on one shared `Calls D`).
* `reader-agree` (`Bridges 1–6`): `grid_agreeStep_of_issued` (`selector = none` step agreement).
* `reader-456` (`N1–N7`):
  - `N1` (`ReaderForwardLeaves2752`): `tagInputs2752` (`T`, `rep`, `hu`, `full`),
  - `N2` (`ReaderFocusedFoot2752`): `focused_replace`, `focusedFoot_same`, `extra_scan_fixed`,
  - `N3` (`ReaderKernelMatch2752`): `decode_kernel`, `match_rows`, `matchedPerm2752`, `matchedTab2752`,
  - `N4` (`SignLogInstalledGridTransport2752`): `columnOfCounts`, `prescribed_of_transport`, `matchedRoom2752`,
  - `N5a/N5b` (`ReaderInstalledTransport2752`): `matchedMemberTab2752`, `transported_background`,
  - `N6` (`SignLogInstalledGridUsableRecord2752`): `Template.usable_record`,
  - `N7` (`ReaderSourceObservation2752`): `gridTag`, `gridObs`, `observation_count_le`, `suffix_bill`.
* `reader-hyp2` (`K0–K4`):
  - `K0` (`Uniform2752NonceDirectCache`): `DirectData`, `directRows`, `directFixed`, `directScan`, `directCache`,
  - `K1` (`ReaderQuarterShift2752`): `phiShift`, `phiShiftEquiv`, `fresh_card_eq`,
  - `K2` (`ReaderConcreteKernel2752`): `prodDraw`, `liftedPerm2752`, `liftedMemberTab2752`, `idle_of_perm`, `rowCount_card_of_perm`, `DecodedKernel.fiberEquiv`,
  - `K3` (`ReaderMenuMaskStable2752`): `liveCount_le_of_fiber_shift`, `columnLaw_of_fiber_shift`, `liftedRoom_of_columnLaw`,
  - `K4` (`ReaderConcretePopulation2752`): `ConcretePopulationSpec` discharging `(2)` (`P`, `neSpace`, `hRows`, `Usable`, `X`, `count`, `transfer`, `tagRow`, `obsHead`, `rowCount`).

Only `(3)` (`4.4/4.5` `GridData`, walk/scan/agreeStep, and residual budget/population inequalities)
remains open in `RemainingReaderHypotheses`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (Tail Branch P)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config erun signal)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask
  (avgKeys nu productFail layoutDeep upperHiTop upperHiSuffix upperHiBranch UpperRow OwnerRow
   L2752 W2752)
open Uniform2754.Compiler.Tape.ReaderService (Desk Bid)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase paidBase_ft paidBase_fs paidBase_fb paidBase_fo)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation
  (gridTag gridObs observation_count_le suffix_bill)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Tape.Channel (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp ind GridData gridServiceP gridDestP gridIEP key Run IsSign
   IGen ILaunch StepsOff HitDQ HitMid HitUp J states readerGamma readerGamma')
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Supplier)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (runTrial IssuedEvidence directScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank extra sites trials messages)
open scoped ENNReal Classical BigOperators
noncomputable section

/-! ## Discharged (1) `rows` (`1.1.1.9`) and (4) abstract `TagLeafProjection` (`1.1.1.12`) -/

/-- **1.1.1.9 (`ReaderInputs.rows`):** unconditional `RowsPremise D Ut Us Ub Uo` via the
4-decision graph over `avgKeys nu (Experiment.original D)` (from `b6e722164f`). -/
def reader_rows
    (D : Finset ShrincsGolf.Query)
    (Ut : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : RawTable → ShrincsGolf.SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : RawTable → ShrincsGolf.SecretKey → OwnerRow (layoutDeep D)) :
    RowsPremise D Ut Us Ub Uo :=
  let B₀ := (Fin 412 → Prop) × (Tail → Prop) × (Branch → Prop) × (P → Prop)
  let record : RawTable × Experiment.Seed D → B₀ := fun k =>
    (fun t => (Ut k.1 k.2.1).W t k.2.2,
     fun s => (Us k.1 k.2.1).W s k.2.2,
     fun b => (Ub k.1 k.2.1).W b k.2.2,
     fun p => (Uo k.1 k.2.1).W p k.2.2)
  let K := avgKeys nu (Experiment.original D)
  { B₀ := B₀
    record := record
    bt := fun v => v.1
    bs := fun v => v.2.1
    bb := fun v => v.2.2.1
    bo := fun v => v.2.2.2
    rec_top := fun _ _ _ _ => Iff.rfl
    rec_suffix := fun _ _ _ _ => Iff.rfl
    rec_branch := fun _ _ _ _ => Iff.rfl
    rec_owner := fun _ _ _ _ => Iff.rfl
    B := B₀
    keep := id
    joint := (fun k => (k, record k)) <$> K
    joint_fst := by
      rw [← LawfulFunctor.comp_map]
      exact LawfulFunctor.id_map _
    rec_keep := by
      intro z hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rfl }

/-- **1.1.1.12 (abstract per-tag leaf projection):** projects any concrete tag index `B`
to `(carry, coins, pk, desk)` to feed `Uniform2752ReaderPanels.panels` and `panels_service`. -/
structure TagLeafProjection (B : Type) where
  carry : B → Carry point2752
  coins : B → Coins
  pk : B → ShrincsGolf.PublicKey
  desk : B → Desk images2752.sizes

/-- `ReaderLeaf` induced by a `TagLeafProjection`. -/
def TagLeafProjection.leaf {B : Type} (proj : TagLeafProjection B) (b : B) : ReaderLeaf where
  carry := proj.carry b
  coins := proj.coins b
  pk := proj.pk b
  desk := proj.desk b

section VisibleProjection
open Uniform2754.Compiler.Tape.ReaderService
open Short2755.Primary.RootGame.Alias29.External (Game)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab)
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)

/-- Use the responses obtained on one family of raw paths with the original tag data. -/
theorem TagLeafProjection.of_visible_tests {I B : Type} {n : ℕ}
    (C : I → VisibleDesk.Copy images2752.sizes B n) (fib : B → FibTab)
    (bids : B → List (Entry images2752.sizes) → Query → Bid)
    (carry : B → Carry point2752) (coins : B → Coins) (pk : B → PublicKey)
    (h : VisibleDesk.Tests C fib) :
    ∃ p : TagLeafProjection B,
      p.carry = carry ∧ p.coins = coins ∧ p.pk = pk ∧
      (∀ b, (p.desk b).selector = fib b) ∧
      (∀ b, (p.desk b).bid = bids b) ∧
      ∀ i, (C i).Matches (p.desk (C i).tag) := by
  obtain ⟨desk, selector, bid, matches⟩ := VisibleDesk.sufficient C fib bids h
  exact ⟨⟨carry, coins, pk, desk⟩, rfl, rfl, rfl, selector, bid, matches⟩

/-- Install one bid assignment for every copy and retain the response panel of each tag. -/
theorem TagLeafProjection.with_paid_bids {I B : Type} (p : TagLeafProjection B)
    (pg : Programs images2752.sizes) (a : Adversary images2752.sizes) (q : ℕ)
    (tag : I → B) (game : I → Game Answer) (atom : I → ReaderAtom q)
    (need : I → Prop) (r : B × ReaderLeaf.DeskKey → Fin 14) (cost : I → ℚ)
    (ok : ReaderLeaf.rowTest pg a q p.leaf tag game atom need r cost) :
    ∃ p' : TagLeafProjection B,
      p'.carry = p.carry ∧ p'.coins = p.coins ∧ p'.pk = p.pk ∧
      (∀ b, (p'.desk b).panel = (p.desk b).panel) ∧
      (∀ b, Priced (p'.desk b).quote) ∧
      ReaderLeaf.pays pg a q tag game atom cost p'.leaf ∧
      ReaderLeaf.marks pg a q tag game atom need p'.leaf := by
  obtain ⟨A, fit, fee, hit⟩ := ReaderLeaf.sufficient_rows pg a q p.leaf tag game atom need r cost ok
  let p' : TagLeafProjection B := {p with desk := fun b => (ReaderLeaf.bidding p.leaf A b).desk}
  exact ⟨p', rfl, rfl, rfl, fun _ => rfl, ReaderLeaf.bid_priced p.leaf A fit, fee, hit⟩

#print axioms TagLeafProjection.of_visible_tests
#print axioms TagLeafProjection.with_paid_bids
end VisibleProjection

/-- `panels` induced by a `TagLeafProjection`. -/
def TagLeafProjection.panels {Z : Type} [Fintype Z] (D : Finset ShrincsGolf.Query)
    (T : Tags (RawTable × Experiment.Seed D) Z) (proj : TagLeafProjection T.B) :
    T.B → PhysicalTag SignerLog.sub.sizes Empty :=
  panels D T proj.leaf

/-- `panels_service` for any `TagLeafProjection`, discharging `s.Four`, `s.Calm`, and `service = some s`. -/
theorem TagLeafProjection.panels_service {Z : Type} [Fintype Z] (D : Finset ShrincsGolf.Query)
    (T : Tags (RawTable × Experiment.Seed D) Z) (proj : TagLeafProjection T.B)
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ) (b₀ b : T.B) :
    ∃ s, (slots T a Q (proj.panels D T) b₀ (some b)).service = some s ∧ s.Four ∧ s.Calm :=
  panels_service D T proj.leaf a Q b₀ b

/-- Inhabited `TagLeafProjection` witness (constant default leaf, from `b6e722164f`). -/
def defaultTagLeafProjection (B : Type) : TagLeafProjection B where
  carry _ _ _ _ _ _ := ⟨0, Nat.zero_lt_succ 75722⟩
  coins _ _ := 0
  pk _ := 0
  desk _ :=
    { back := 0
      selector := fun _ => 0
      payload := fun _ _ _ => none
      partialWord := fun _ _ => none
      bid := fun _ _ => ⟨⟨0, Nat.zero_lt_succ 13⟩, false, fun _ => False⟩ }

/-- Remaining named open hypotheses required to construct `BoundsOpenHypotheses` and
`LogReader a Q` on the concrete carrier `Ω := S.P.space (Q - 6)`, after wiring:
* `ft, fs, fb, fo` from `ReaderPaidCylinder2752` (`M1–M5`),
* `rows : RowsPremise` from `reader_rows` (`1.1.1.9`),
* `TagInputs` (`T, rep, hu, full`) from `ReaderForwardLeaves2752` (`N1`),
* `panels` and `panels_service` from `TagLeafProjection` (`1.1.1.12`),
* `tag`, `obs`, `atomCount`, and `localPay` from `ReaderSourceObservation2752` (`N7`),
* `(2)` (`P`, `neSpace`, `hRows`, `Usable := S.B.usable`, `X := S.B.score a Q`, `count`,
  `transfer`, `tagRow`, `obsHead`, `rowCount`) from `ReaderConcretePopulation2752` (`K0–K4`).

Only `(3)` (`4.4/4.5` `GridData`, walk/scan/agreeStep, and residual inequalities) remains here. -/
structure RemainingReaderHypotheses
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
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
  /-- Fee `fee` and bad event `η` on `Ω := S.P.space (Q - 6)`. -/
  fee : PairValues (S.P.space (Q - 6))
  η : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  /-- Idle copies pay zero fee and trigger no `η`. -/
  idle : ∀ i : ReaderCharge.PairGrid (S.P.space (Q - 6)),
    letI : Nonempty (Fin S.dk.N) := S.neFin
    gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow i = none →
      fee i.1 i.2.1 i.2.2 + ind (η i.1 i.2.1 i.2.2) = 0
  /-- Per-copy fee and `η` bounds feeding `N7` `suffix_bill` → `localPay`. -/
  hfee : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))),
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
    let u := gridObs _ _ a D Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      castQ (fee i.1 i.2.1 i.2.2) ≤
        s.suffixFee u.2.2
          { (erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2 ^ 40) emptyCore).1 with
            otherBad := false }
  hη : ∀ b₀ b (i : ReaderCharge.PairGrid (S.P.space (Q - 6))),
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
    let u := gridObs _ _ a D Q (Fin S.dk.N) S.P S.obsHead i
    gridTag _ _ a D Q (Fin S.dk.N) S.P S.tagRow i = some b →
      η i.1 i.2.1 i.2.2 →
        signal g (erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2 ^ 40) emptyCore).1 ∨
        s.suffixHit u.2.2
          { (erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2 ^ 40) emptyCore).1 with
            otherBad := false }
  /-- Installed `GridData` placement pinned to `S.B`, step-agreement `IssuedEvidence` (`D4`),
  and residual inequalities on `S.P.space (Q - 6)`. -/
  GD : GridData images2752.sizes Empty Supplier.Var {ω : S.P.space (Q - 6) // S.B.usable ω}
  Tf : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    ShrincsGolf.Query → BitVec 256
  hΔ : GD.Δ = S.B.layer
  hgate : GD.gate Tf = S.B.gate
  Keep : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  I : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  L : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  y : _root_.Alias29.U2754.Digest.Answer
  Active : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop
  hAct : ∀ ω a' s' i, Active ω a' s' i →
    letI := S.memberTab
    (runTrial S.rows Q (sites a Q) S.back (trials a Q) (ω.1, a', s')).Active i
  /-- Single named step-agreement input (`carbon-2` 4.5); `agreeStep` is derived via
  `Uniform2752.Reader.AgreeStep.grid_agreeStep_of_issued` (`opus-b1` D4). -/
  issued :
    letI := S.memberTab
    IssuedEvidence S.rows Q (sites a Q) S.back (trials a Q)
  Fits : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop
  xsA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    List _root_.Alias29.U2754.Digest.Answer
  yA : {ω : S.P.space (Q - 6) // S.B.usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    _root_.Alias29.U2754.Digest.Answer
  D0 : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  M : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  A : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  H0 : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Z : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Hu : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Kc : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  star : S.P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Jx : S.P.space (Q - 6) → ℚ
  x1 : ∀ ω a' s', S.B.score a Q ω a' s' ≤ 1
  hX : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    S.B.score a Q ω.1 a' s' ≤ ind (Keep ω.1 a' s')
  fits : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s' j) →
    ∀ i < Q - 6, IsSign (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i → Fits ω a' s' i
  hIL : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ILaunch (machinePrograms images2752) (key a' s')
      (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
      (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6)
      (gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s') (Active ω a' s') (Fits ω a' s') → I ω.1 a' s'
  so : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    StepsOff (machinePrograms images2752) (key a' s')
      (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
      (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω)
      (fun _ => 1) (Keep ω.1 a' s') (gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
      (IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6)) False
      (I ω.1 a' s' ∨ L ω.1 a' s') False (η ω.1 a' s') point2752 (xsA ω a' s') (yA ω a' s') (Q - 6)
  signal : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s' j) →
    (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
        (gridDestP GD.Δ S.B.suffix S.B.tree S.B.labels (GD.gate Tf) ω a' s')
        (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) i =
      Run (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (S.B.labels ω) i) →
    Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752
      (xsA ω a' s') (yA ω a' s') →
    η ω.1 a' s'
  hD0 : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω) (GD.Q ω) (GD.zavail ω) i) ≤ D0 ω.1 a' s'
  hM : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω) (GD.M ω) (GD.hid ω) i) ≤ M ω.1 a' s'
  hA : ∀ (ω : {ω : S.P.space (Q - 6) // S.B.usable ω}) a' s',
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (S.B.labels ω) (S.B.tree ω) (S.B.suffix ω) (GD.U ω) i) ≤ A ω.1 a' s'
  hJ : ∀ ω : {ω : S.P.space (Q - 6) // S.B.usable ω},
    (J (states (S.B.labels ω) (gridServiceP GD.Δ S.B.suffix ω) (S.B.tree ω) (Q - 6)) : ℚ) ≤ Jx ω.1
  d0 : ∀ ω a' s', 0 ≤ D0 ω a' s'
  m0 : ∀ ω a' s', 0 ≤ M ω a' s'
  a0 : ∀ ω a' s', 0 ≤ A ω a' s'
  z0 : ∀ ω a' s', 0 ≤ Z ω a' s'
  j0 : ∀ ω, 0 ≤ Jx ω
  eD : (∑ ω, ∑ a', ∑ s', D0 ω a' s') ≤ ∑ ω, ∑ a', ∑ s', H0 ω a' s'
  eM : (∑ ω, ∑ a', ∑ s', M ω a' s') ≤ readerGamma * ∑ ω, ∑ a', ∑ s', Z ω a' s'
  eA : (∑ ω, ∑ a', ∑ s', A ω a' s') ≤ ∑ ω, ∑ a', ∑ s', Hu ω a' s'
  budget : ∀ ω a' s', floorQ * Jx ω + H0 ω a' s' + readerGamma' * Z ω a' s' +
    Hu ω a' s' + floorQ * star ω a' s' ≤ fee ω a' s'
  hI_pop : (∑ ω, ∑ a', ∑ s', ind (I ω a' s')) ≤
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) / 2 ^ 1500 +
      119808 * floorQ * ∑ ω, ∑ a', ∑ s', Kc ω a' s'
  hKb : ∀ ω, 119808 * (∑ a', ∑ s', Kc ω a' s') ≤ (∑ a', ∑ s', star ω a' s') +
    119808 * (∑ a', ∑ s', M ω a' s') +
      3115008 * 2 ^ 40 * ((2 ^ 128 : ℕ) * (2 ^ 128 : ℕ) : ℚ) * ind (¬ S.B.usable ω)
  hL_pop : (∑ ω, ∑ a', ∑ s', ind (L ω a' s')) ≤
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) * (6 * (Q - 6 : ℕ) * floorQ ^ 2)

/-- Assemble `BoundsOpenHypotheses` on `Ω := S.P.space (Q - 6)` using `N1` (`tagInputs2752`),
`N7` (`gridTag`, `gridObs`, `observation_count_le`, `suffix_bill`), and `K0–K4` (`ConcretePopulationSpec`). -/
def boundsOpenOfInputs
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
    {S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _)}
    (h : RemainingReaderHypotheses a Q input sel proj S)
    (b₀ : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B) :
    BoundsOpenHypotheses a Q (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))
      (tagInputs2752 (domain a Q)
        (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
        (paidBase (bank a Q) input) sel)
      proj.leaf b₀ (S.P.space (Q - 6)) S.B.usable (S.B.score a Q) h.fee h.η :=
  letI : Nonempty (Fin S.dk.N) := S.neFin
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  { count := S.count
    tag := gridTag _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow
    obs := gridObs _ _ a (domain a Q) Q (Fin S.dk.N) S.P S.obsHead
    idle := h.idle
    localPay := fun b i hi =>
      suffix_bill _ _ _ (h.fee i.1 i.2.1 i.2.2) (h.η i.1 i.2.1 i.2.2)
        (h.hfee b₀ b i hi) (h.hη b₀ b i hi)
    atomCount := fun b y =>
      observation_count_le _ _ a (domain a Q) Q (Fin S.dk.N) S.P
        (slots _ a Q (proj.panels (domain a Q) _) b₀)
        (tagInputs2752 (domain a Q)
          (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
          (paidBase (bank a Q) input) sel).hu
        S.tagRow S.obsHead (S.rowCount b₀) S.hRows b y
    V := Supplier.Var
    GD := h.GD
    Tf := h.Tf
    dω := S.B.suffix
    tω := S.B.tree
    xω := S.B.labels
    Keep := h.Keep
    I := h.I
    L := h.L
    y := h.y
    Active := h.Active
    Fits := h.Fits
    xsA := h.xsA
    yA := h.yA
    D0 := h.D0
    M := h.M
    A := h.A
    H0 := h.H0
    Z := h.Z
    Hu := h.Hu
    Kc := h.Kc
    star := h.star
    Jx := h.Jx
    x1 := h.x1
    hX := h.hX
    agreeStep :=
      letI := S.memberTab
      _root_.Uniform2752.Reader.AgreeStep.grid_agreeStep_of_issued S.rows Q (sites a Q) S.back
        (trials a Q) (bank a Q) (messages a Q)
        (directScan S.d (bank a Q) Q (sites a Q) S.back) h.issued
        h.GD h.Tf S.B.suffix S.B.tree S.B.labels h.Keep h.Active
        h.hΔ rfl rfl rfl h.hgate h.hAct
    fits := h.fits
    hIL := h.hIL
    so := h.so
    signal := h.signal
    hD0 := h.hD0
    hM := h.hM
    hA := h.hA
    hJ := h.hJ
    d0 := h.d0
    m0 := h.m0
    a0 := h.a0
    z0 := h.z0
    j0 := h.j0
    eD := h.eD
    eM := h.eM
    eA := h.eA
    budget := h.budget
    hI_pop := h.hI_pop
    hKb := h.hKb
    hL_pop := h.hL_pop }

/-- Full `LogReader a Q` assembly wiring `M1–M5` (`reader_ft/fs/fb/fo`), `N1` (`tagInputs2752`),
`N7` (`observation_count_le` + `suffix_bill`), `K0–K4` (`ConcretePopulationSpec`), and
`BoundsOpenHypotheses.bounds`. -/
def logReaderOfInputs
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
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))
    (h : RemainingReaderHypotheses a Q input sel proj S) :
    LogReader a Q :=
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  let D := domain a Q
  let hb := bank a Q
  let C := paidBase hb input
  let Ut := fun (_ : RawTable) (_ : SecretKey) => Ut₀ hb C
  let Us := fun (_ : RawTable) (_ : SecretKey) => Us₀ hb C
  let Ub := fun (_ : RawTable) (_ : SecretKey) => Ub₀ hb C
  let Uo := fun (_ : RawTable) (_ : SecretKey) => Uo₀ hb C
  let tg := tagInputs2752 D Ut Us Ub Uo hb C sel
  physicalReader a Q D Ut Us Ub Uo
    low hi (scope_log a (extra a Q))
    (fun _ _ => paidBase_ft hb input) (fun _ _ => paidBase_fs hb input)
    (fun _ _ => paidBase_fb hb input) (fun _ _ => paidBase_fo hb input)
    (reader_rows D Ut Us Ub Uo)
    tg.T tg.rep_tags tg.hu tg.full
    (proj.panels D tg.T)
    (fun b₀ => (boundsOpenOfInputs h b₀).bounds)
    S.transfer

#print axioms reader_rows
#print axioms TagLeafProjection.panels_service
#print axioms defaultTagLeafProjection
#print axioms boundsOpenOfInputs
#print axioms logReaderOfInputs

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
