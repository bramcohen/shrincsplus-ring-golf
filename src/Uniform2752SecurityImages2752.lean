import Uniform2752ColumnsTargets
import Uniform2752Leaf221Glue
import Uniform2752RunDomain
import Uniform2752MaskRecord
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint
def win (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ) : ℝ≥0∞ :=
 Pr[fun (won, calls) => won = true ∧ calls ≤ Q | _root_.Alias29.U2752.images2752.securityExperiment a]
structure RowsPremise (Dm : Finset ShrincsGolf.Query)
  (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
  (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
  (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
  (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)) where
 B₀ : Type
 record : _root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm → B₀
 bt : B₀ → Fin 412 → Prop
 bs : B₀ → _root_.Short2755.Primary.RootGame.FitsCert.Tail → Prop
 bb : B₀ → _root_.Short2755.Primary.RootGame.FitsCert.Branch → Prop
 bo : B₀ → _root_.Short2755.Primary.RootGame.FitsCert.P → Prop
 rec_top : ∀ ρ sk y t, (Ut ρ sk).W t y ↔ bt (record (ρ, (sk, y))) t
 rec_suffix : ∀ ρ sk y s, (Us ρ sk).W s y ↔ bs (record (ρ, (sk, y))) s
 rec_branch : ∀ ρ sk y b, (Ub ρ sk).W b y ↔ bb (record (ρ, (sk, y))) b
 rec_owner : ∀ ρ sk y p, (Uo ρ sk).W p y ↔ bo (record (ρ, (sk, y))) p
 B : Type
 keep : B → B₀
 joint : ProbComp ((_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) × B)
 joint_fst : Prod.fst <$> joint = _root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)
 rec_keep : ∀ z ∈ support joint, record z.1 = keep z.2
structure Reader2752 (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ) where
 Dm : Finset ShrincsGolf.Query
 hDm : _root_.Uniform2752.Reuse.Mask.runDomain2752 a ⊆ Dm
 K : Type
 keyRec : ShrincsGolf.SecretKey → K
 Ut : K → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
 Us : K → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
 Ub : K → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
 Uo : K → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)
 ft : ∀ k t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut k) t x 3
 fs : ∀ k s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us k) s x 2
 fb : ∀ k b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub k) b x 1
 fo : ∀ k p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo k) p x
 rows : RowsPremise Dm (fun _ sk => Ut (keyRec sk)) (fun _ sk => Us (keyRec sk))
  (fun _ sk => Ub (keyRec sk)) (fun _ sk => Uo (keyRec sk))
 Bx : Type
 recMap : _root_.Uniform2752.Reuse.Mask.RecordMap Dm K Bx keyRec
 Msg : Type
 C : Type
 [fMsg : Fintype Msg]
 [dMsg : DecidableEq Msg]
 [fC : Fintype C]
 coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C
 v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752
 adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer
 amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞
 cmp : Comparison point2752 (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752rec keyRec Ut Us Ub Uo))
  coin v adv (fun _ _ => 0) Q amount (fun _ => 0)
 top : win a Q ≤ ENNReal.ofReal (biasFactor:ℝ) *
  expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount
attribute [instance] Reader2752.fMsg Reader2752.dMsg Reader2752.fC
def Reader2752.decisionBit {a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes} {Q : ℕ}
    (r : Reader2752 a Q) (z : _root_.Alias29.U2754.Images.RawTable × Experiment.Seed r.Dm) : Prop :=
 _root_.Short2755.Primary.RootGame.CellChoice.Build.KeyTail.usable
  (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 r.Dm)
    (_root_.Uniform2752.Reuse.Mask.W2752rec r.keyRec r.Ut r.Us r.Ub r.Uo) z)
theorem Reader2752.decision_factor {a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes}
  {Q : ℕ} (r : Reader2752 a Q) :
  ∃ g : r.Bx → Prop, ∀ z, r.decisionBit z ↔ g (r.recMap.recB z) :=
 _root_.Uniform2752.Reuse.Mask.usable_measurable r.keyRec r.Ut r.Us r.Ub r.Uo r.recMap
theorem security_images2752
  (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ), 380724 ≤ Q → Q - 2 ≤ 2^127 →
    Reader2752 a Q)
  (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
    Reentry.ScalarCell.TBounds k i (Targets.tgt33 k i).1 (Targets.tgt33 k i).2.1 (Targets.tgt33 k i).2.2)
  (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
  (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
  (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
    (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .keygen sk)) :
  _root_.Alias29.U2752.images2752.Security := by
 have zero : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ),
   Q < 380724 → win a Q = 0 := by
  intro a Q hQ
  have h0 := _root_.Alias29.Contest.security_below_keygen_of
   (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752) 380724 hkg a Q hQ
  rw [_root_.Alias29.Contest.machine_experiment] at h0
  exact h0
 refine _root_.Uniform2752.Leaf221Glue.security_of_leaf _root_.Alias29.U2752.images2752 win
  (fun _ _ _ => le_rfl) ?_ ?_
 · intro a Q h3 hhi
   by_cases hs : Q < 380724
   · rw [zero a Q hs]; exact bot_le
   let r := R a Q (not_lt.mp hs) hhi
   have := security_2752_targets (fun _ sk => r.Ut (r.keyRec sk)) (fun _ sk => r.Us (r.keyRec sk))
    (fun _ sk => r.Ub (r.keyRec sk)) (fun _ sk => r.Uo (r.keyRec sk)) r.coin r.v r.adv Q r.amount (win a Q)
    (fun _ sk => r.ft (r.keyRec sk)) (fun _ sk => r.fs (r.keyRec sk)) (fun _ sk => r.fb (r.keyRec sk))
    (fun _ sk => r.fo (r.keyRec sk)) hT hM1 hH1 h3 hhi r.cmp r.top
   refine this.trans (le_of_eq ?_)
   congr 1
 · intro a Q _ h3
   exact (le_of_eq (zero a Q (by omega))).trans bot_le
#print axioms security_images2752
#print axioms Reader2752.decision_factor
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
