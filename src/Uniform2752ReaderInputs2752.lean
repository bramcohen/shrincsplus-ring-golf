import ReaderPaidCylinder2752
import Uniform2752ReaderAgreeStep2752
import ReaderForwardLeaves2752
import ReaderFocusedFoot2752
import ReaderKernelMatch2752
import SignLogInstalledGridTransport2752
import ReaderInstalledTransport2752
import SignLogInstalledGridUsableRecord2752
import ReaderSourceObservation2752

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

Every hypothesis that remains open is explicitly named in `RemainingReaderHypotheses`.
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
open _root_.Alias29.U2752 (images2752 SignerLog)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask
  (avgKeys nu productFail layoutDeep upperHiTop upperHiSuffix upperHiBranch UpperRow OwnerRow
   L2752 W2752)
open Uniform2754.Compiler.Tape.ReaderService (Desk Bid)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidFocusedCalls reader_ft reader_fs reader_fb reader_fo)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation
  (gridTag gridObs observation_count_le suffix_bill)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Tape.Channel (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp ind GridData gridServiceP gridDestP gridIEP key Run IsSign
   IGen ILaunch StepsOff HitDQ HitMid HitUp J states readerGamma readerGamma')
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
`LogReader a Q` on the concrete carrier `Ω := P.space (Q - 6)`, after wiring:
* `ft, fs, fb, fo` from `ReaderPaidCylinder2752` (`M1–M5`),
* `rows : RowsPremise` from `reader_rows` (`1.1.1.9`, discharged unconditionally),
* `TagInputs` (`T, rep, hu, full`) from `ReaderForwardLeaves2752` (`N1`),
* `panels` and `panels_service` from `TagLeafProjection` (`1.1.1.12`),
* `tag`, `obs`, `atomCount`, and `localPay` from `ReaderSourceObservation2752` (`N7`). -/
structure RemainingReaderHypotheses
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (D : Finset ShrincsGolf.Query) (hb : Bank.book ⊆ D)
    (sel : (forwardLeaves D hb (paidFocusedCalls (D := D) hb)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 D)
        (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
          (Us₀ (paidFocusedCalls (D := D) hb))
          (Ub₀ (paidFocusedCalls (D := D) hb))
          (Uo₀ (paidFocusedCalls (D := D) hb))) k)) → Draw)
    (proj : TagLeafProjection (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T.B)
    (K V : Type) (R' : Type) [Fintype R'] [Nonempty R'] : Type 1 where
  /-- Installed sampling template `P` on `Rows T a D (Tp (min 4 (Q - 2)) × R')`. -/
  P : Template K V (eligible
    (productFail (L2752 D)
      (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb))))
    (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T
    a D (Tp (min 4 (Q - 2)) × R'))
  /-- Nonempty carrier witness on `P.space (Q - 6)`. -/
  [neSpace : Nonempty (P.space (Q - 6))]
  /-- Positive row count on `Rows T a D R'`. -/
  hRows : 0 < Fintype.card (Rows
    (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T
    a D R')
  /-- Usability predicate, score `X`, fee `fee`, and bad event `η` on `Ω := P.space (Q - 6)`. -/
  Usable : P.space (Q - 6) → Prop
  X : PairValues (P.space (Q - 6))
  fee : PairValues (P.space (Q - 6))
  η : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  /-- Unusable exterior count on `P.space (Q - 6)` (`SignedRow.unusableMass`). -/
  count : (Fintype.card {ω : P.space (Q - 6) // ¬ Usable ω} : ℚ) =
    lostMass (productFail (L2752 D)
      (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb))))
      (tagInputs2752 D
        (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb)) hb
        (paidFocusedCalls (D := D) hb) sel).T *
      Fintype.card (P.space (Q - 6))
  /-- Physical transfer bound (`backgroundTransferWith` + `matchedRoom2752`). -/
  transfer : logWin a Q ≤ ShrincsGolf.FAILURE + castQ biasFactor * castQ (gridMean X)
  /-- Row-level tag and observation head (fed into `N7` `gridTag` / `gridObs`). -/
  tagRow : Rows
    (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T
    a D R' →
    Option (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T.B
  obsHead : Rows
    (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T
    a D R' → Starts × DigTab
  /-- Row-level joint `(tagRow, obsHead)` empirical count (discharges `atomCount` via `N7`). -/
  rowCount : ∀ b₀ b (r : Starts) (H : DigTab),
    let tg := tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel
    let F := productFail (L2752 D)
      (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb)))
    castQ ((((univ.filter fun e : Rows tg.T a D R' =>
      tagRow e = some b ∧ obsHead e = (r, H)).card : ℚ) /
      (Fintype.card (Rows tg.T a D R') : ℚ))) =
    castQ (tg.T.w b) *
      Pr[= r | tab (fun _ : Message =>
        (config (ReaderCharge.gameAt F tg.T Q
          (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b)).r0Dist)] *
      Pr[= H | tab (fun _ : Salt × Message =>
        ReaderCharge.optionsAt F tg.T Q
          (slots tg.T a Q (proj.panels D tg.T) b₀) b)]
  /-- Idle copies pay zero fee and trigger no `η`. -/
  idle : ∀ i : ReaderCharge.PairGrid (P.space (Q - 6)),
    gridTag _ _ a D Q R' P tagRow i = none →
      fee i.1 i.2.1 i.2.2 + ind (η i.1 i.2.1 i.2.2) = 0
  /-- Per-copy fee and `η` bounds feeding `N7` `suffix_bill` → `localPay`. -/
  hfee : ∀ b₀ b (i : ReaderCharge.PairGrid (P.space (Q - 6))),
    let tg := tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel
    let F := productFail (L2752 D)
      (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb)))
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    let u := gridObs _ _ a D Q R' P obsHead i
    gridTag _ _ a D Q R' P tagRow i = some b →
      castQ (fee i.1 i.2.1 i.2.2) ≤
        s.suffixFee u.2.2
          { (erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2 ^ 40) emptyCore).1 with
            otherBad := false }
  hη : ∀ b₀ b (i : ReaderCharge.PairGrid (P.space (Q - 6))),
    let tg := tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel
    let F := productFail (L2752 D)
      (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb)))
    let s := (proj.panels D tg.T b).tag (machinePrograms images2752) a (Q - 2)
    let g := ReaderCharge.gameAt F tg.T Q (slots tg.T a Q (proj.panels D tg.T) b₀) tg.hu b
    let u := gridObs _ _ a D Q R' P obsHead i
    gridTag _ _ a D Q R' P tagRow i = some b →
      η i.1 i.2.1 i.2.2 →
        signal g (erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2 ^ 40) emptyCore).1 ∨
        s.suffixHit u.2.2
          { (erun (config g) u.1 u.2.1 (s.player u.2.2) (Q - 2) (2 ^ 40) emptyCore).1 with
            otherBad := false }
  /-- Installed `GridData` placement, step-agreement, and residual inequalities on `P.space (Q - 6)`. -/
  VGrid : Type
  GD : GridData images2752.sizes Empty VGrid {ω : P.space (Q - 6) // Usable ω}
  Tf : {ω : P.space (Q - 6) // Usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    ShrincsGolf.Query → BitVec 256
  dω : {ω : P.space (Q - 6) // Usable ω} → Tp (Q - 6)
  tω : {ω : P.space (Q - 6) // Usable ω} → Raw images2752.sizes Bool
  xω : {ω : P.space (Q - 6) // Usable ω} → Empty × Coord → Label
  Keep : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  I : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  L : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → Prop
  y : _root_.Alias29.U2754.Digest.Answer
  Active : {ω : P.space (Q - 6) // Usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop
  Fits : {ω : P.space (Q - 6) // Usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) → ℕ → Prop
  xsA : {ω : P.space (Q - 6) // Usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    List _root_.Alias29.U2754.Digest.Answer
  yA : {ω : P.space (Q - 6) // Usable ω} → Fin (2 ^ 128) → Fin (2 ^ 128) →
    _root_.Alias29.U2754.Digest.Answer
  D0 : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  M : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  A : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  H0 : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Z : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Hu : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Kc : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  star : P.space (Q - 6) → Fin (2 ^ 128) → Fin (2 ^ 128) → ℚ
  Jx : P.space (Q - 6) → ℚ
  x1 : ∀ ω a' s', X ω a' s' ≤ 1
  hX : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s', X ω.1 a' s' ≤ ind (Keep ω.1 a' s')
  /-- Supplied on active sign steps by `Uniform2752ReaderAgreeStep2752.grid_agreeStep_of_issued`. -/
  agreeStep : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a' s' j) →
    ∀ i < Q - 6,
      real (machinePrograms images2752) (key a' s')
          (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
          (gridServiceP GD.Δ dω ω) (tω ω) i =
        Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i →
      IsSign (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i → Active ω a' s' i →
      real (machinePrograms images2752) (key a' s')
          (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
          (gridServiceP GD.Δ dω ω) (tω ω) (i + 1) =
        Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (i + 1)
  fits : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a' s' j) →
    ∀ i < Q - 6, IsSign (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i → Fits ω a' s' i
  hIL : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s',
    ILaunch (machinePrograms images2752) (key a' s')
      (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
      (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6)
      (gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a' s') (Active ω a' s') (Fits ω a' s') → I ω.1 a' s'
  so : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s',
    StepsOff (machinePrograms images2752) (key a' s')
      (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
      (gridServiceP GD.Δ dω ω) (tω ω) (xω ω)
      (fun _ => 1) (Keep ω.1 a' s') (gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
      (IGen (key a' s') (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6)) False
      (I ω.1 a' s' ∨ L ω.1 a' s') False (η ω.1 a' s') point2752 (xsA ω a' s') (yA ω a' s') (Q - 6)
  signal : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s', Keep ω.1 a' s' →
    ¬ IGen (key a' s') (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) (Q - 6) →
    (¬ ∃ j < Q - 6, gridIEP GD.Δ dω tω xω (GD.gate Tf) ω a' s' j) →
    (∀ i ≤ Q - 6, real (machinePrograms images2752) (key a' s')
        (gridDestP GD.Δ dω tω xω (GD.gate Tf) ω a' s')
        (gridServiceP GD.Δ dω ω) (tω ω) i =
      Run (gridServiceP GD.Δ dω ω) (tω ω) (xω ω) i) →
    Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event point2752
      (xsA ω a' s') (yA ω a' s') →
    η ω.1 a' s'
  hD0 : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s',
    ind (∃ i < Q - 6, HitDQ (GD.Δ ω) (xω ω) (tω ω) (dω ω) (GD.Q ω) (GD.zavail ω) i) ≤ D0 ω.1 a' s'
  hM : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s',
    ind (∃ i < Q - 6, HitMid (GD.Δ ω) (xω ω) (tω ω) (dω ω) (GD.M ω) (GD.hid ω) i) ≤ M ω.1 a' s'
  hA : ∀ (ω : {ω : P.space (Q - 6) // Usable ω}) a' s',
    ind (∃ i < Q - 6, HitUp (GD.Δ ω) (xω ω) (tω ω) (dω ω) (GD.U ω) i) ≤ A ω.1 a' s'
  hJ : ∀ ω : {ω : P.space (Q - 6) // Usable ω},
    (J (states (xω ω) (gridServiceP GD.Δ dω ω) (tω ω) (Q - 6)) : ℚ) ≤ Jx ω.1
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
    ((Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) / 2 ^ 1500 +
      119808 * floorQ * ∑ ω, ∑ a', ∑ s', Kc ω a' s'
  hKb : ∀ ω, 119808 * (∑ a', ∑ s', Kc ω a' s') ≤ (∑ a', ∑ s', star ω a' s') +
    119808 * (∑ a', ∑ s', M ω a' s') +
      3115008 * 2 ^ 40 * ((2 ^ 128 : ℕ) * (2 ^ 128 : ℕ) : ℚ) * ind (¬ Usable ω)
  hL_pop : (∑ ω, ∑ a', ∑ s', ind (L ω a' s')) ≤
    ((Fintype.card (P.space (Q - 6)) : ℚ) * (2 ^ 128 * 2 ^ 128)) * (6 * (Q - 6 : ℕ) * floorQ ^ 2)

attribute [instance] RemainingReaderHypotheses.neSpace

/-- Assemble `BoundsOpenHypotheses` on `Ω := h.P.space (Q - 6)` using `N1` (`tagInputs2752`)
and `N7` (`gridTag`, `gridObs`, `observation_count_le`, `suffix_bill`). -/
def boundsOpenOfInputs
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {D : Finset ShrincsGolf.Query} {hb : Bank.book ⊆ D}
    {sel : (forwardLeaves D hb (paidFocusedCalls (D := D) hb)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 D)
        (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
          (Us₀ (paidFocusedCalls (D := D) hb))
          (Ub₀ (paidFocusedCalls (D := D) hb))
          (Uo₀ (paidFocusedCalls (D := D) hb))) k)) → Draw}
    {proj : TagLeafProjection (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T.B}
    {K V R' : Type} [Fintype R'] [Nonempty R']
    (h : RemainingReaderHypotheses a Q D hb sel proj K V R')
    (b₀ : (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T.B) :
    BoundsOpenHypotheses a Q D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb))
      (tagInputs2752 D
        (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb)) hb
        (paidFocusedCalls (D := D) hb) sel)
      proj.leaf b₀ (h.P.space (Q - 6)) h.Usable h.X h.fee h.η where
  count := h.count
  tag := gridTag _ _ a D Q R' h.P h.tagRow
  obs := gridObs _ _ a D Q R' h.P h.obsHead
  idle := h.idle
  localPay b i hi :=
    suffix_bill _ _ _ (h.fee i.1 i.2.1 i.2.2) (h.η i.1 i.2.1 i.2.2)
      (h.hfee b₀ b i hi) (h.hη b₀ b i hi)
  atomCount b y :=
    observation_count_le _ _ a D Q R' h.P
      (slots _ a Q (proj.panels D _) b₀)
      (tagInputs2752 D
        (Ut₀ (paidFocusedCalls (D := D) hb))
        (Us₀ (paidFocusedCalls (D := D) hb))
        (Ub₀ (paidFocusedCalls (D := D) hb))
        (Uo₀ (paidFocusedCalls (D := D) hb)) hb
        (paidFocusedCalls (D := D) hb) sel).hu
      h.tagRow h.obsHead (h.rowCount b₀) h.hRows b y
  V := h.VGrid
  GD := h.GD
  Tf := h.Tf
  dω := h.dω
  tω := h.tω
  xω := h.xω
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
  agreeStep := h.agreeStep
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
  hL_pop := h.hL_pop

/-- Full `LogReader a Q` assembly wiring `M1–M5` (`reader_ft/fs/fb/fo`), `N1` (`tagInputs2752`),
`N7` (`observation_count_le` + `suffix_bill`), and `BoundsOpenHypotheses.bounds`. -/
def logReaderOfInputs
    (a : ShrincsGolf.Adversary SignerLog.sub.sizes) (Q : ℕ)
    (low : 380724 ≤ Q) (hi : Q - 2 ≤ 2 ^ 127)
    (D : Finset ShrincsGolf.Query) (domain : logDomain a ⊆ D) (hb : Bank.book ⊆ D)
    (sel : (forwardLeaves D hb (paidFocusedCalls (D := D) hb)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 D)
        (W2752 (Ut₀ (paidFocusedCalls (D := D) hb))
          (Us₀ (paidFocusedCalls (D := D) hb))
          (Ub₀ (paidFocusedCalls (D := D) hb))
          (Uo₀ (paidFocusedCalls (D := D) hb))) k)) → Draw)
    (proj : TagLeafProjection (tagInputs2752 D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)) hb
      (paidFocusedCalls (D := D) hb) sel).T.B)
    {K V R' : Type} [Fintype R'] [Nonempty R']
    (h : RemainingReaderHypotheses a Q D hb sel proj K V R') :
    LogReader a Q :=
  let tg := tagInputs2752 D
    (Ut₀ (paidFocusedCalls (D := D) hb))
    (Us₀ (paidFocusedCalls (D := D) hb))
    (Ub₀ (paidFocusedCalls (D := D) hb))
    (Uo₀ (paidFocusedCalls (D := D) hb)) hb
    (paidFocusedCalls (D := D) hb) sel
  physicalReader a Q D
    (Ut₀ (paidFocusedCalls (D := D) hb))
    (Us₀ (paidFocusedCalls (D := D) hb))
    (Ub₀ (paidFocusedCalls (D := D) hb))
    (Uo₀ (paidFocusedCalls (D := D) hb))
    low hi domain
    (reader_ft hb) (reader_fs hb) (reader_fb hb) (reader_fo hb)
    (reader_rows D
      (Ut₀ (paidFocusedCalls (D := D) hb))
      (Us₀ (paidFocusedCalls (D := D) hb))
      (Ub₀ (paidFocusedCalls (D := D) hb))
      (Uo₀ (paidFocusedCalls (D := D) hb)))
    tg.T tg.rep_tags tg.hu tg.full
    (proj.panels D tg.T)
    (fun b₀ => (boundsOpenOfInputs h b₀).bounds)
    h.transfer

#print axioms reader_rows
#print axioms TagLeafProjection.panels_service
#print axioms defaultTagLeafProjection
#print axioms boundsOpenOfInputs
#print axioms logReaderOfInputs

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
