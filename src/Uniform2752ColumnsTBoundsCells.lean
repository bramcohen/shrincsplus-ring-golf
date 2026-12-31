import Uniform2752ColumnsCellData
import Uniform2752ColumnsTargets
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
noncomputable section
variable {k : Fin 3} {i : Fin 28}
theorem CellDataV.tbounds (d : CellDataV k i) {m h f : ℚ}
  (hm : d.meanRoot ≤ m) (hh : (∑ j, d.w j * Phi d.a d.b (d.L j) 2) ≤ h) (hf : d.feeRoot ≤ f) :
  ScalarCell.TBounds k i m h f := by
 have hc : 0 ≤ Load.unitCap k := Load.capPos k
 have hW := ScalarCell.width_pos
 have key : ∀ (θ : ℚ) (g : d.ι → ℚ), 0 ≤ θ →
   (∀ j, fee1 (d.ν j) (d.Z j) θ ≤ Load.unitCap k * g j) →
   rd k i (ordFeeAt θ) ≤ Load.unitCap k * ∑ j, d.w j * g j := by
  intro θ g hθ hg
  refine (d.hfeeAt θ hθ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc d.w j * fee1 (d.ν j) (d.Z j) θ ≤ d.w j * (Load.unitCap k * g j) :=
        mul_le_mul_of_nonneg_left (hg j) (d.hw0 j)
   _ = Load.unitCap k * (d.w j * g j) := by ring
 refine ⟨?_, ?_, ?_⟩
 · refine (key 0 (fun j => d.L j 0) le_rfl fun j => ?_).trans (mul_le_mul_of_nonneg_left hm hc)
   have l := d.lane j 0 (by norm_num)
   rwa [Th_zero] at l
 · have e : Moment.width / 4 = ((1:ℚ)/2)^2 * Moment.width := by ring
   rw [e]
   exact (key _ (fun j => Phi d.a d.b (d.L j) 2) (by positivity) fun j =>
    root_fee_env (d.ν j) (d.Z j) (d.hZ j) (d.L j) (Load.unitCap k) d.a d.b d.t16
     d.ha d.hb d.hab d.ht d.hwid (d.lane j) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left hh hc)
 · have e : Moment.width = ((1:ℚ)/2)^0 * Moment.width := by ring
   rw [e]
   exact (key _ (fun j => Phi d.a d.b (d.L j) 0) (by positivity) fun j =>
    root_fee_env (d.ν j) (d.Z j) (d.hZ j) (d.L j) (Load.unitCap k) d.a d.b d.t16
     d.ha d.hb d.hab d.ht d.hwid (d.lane j) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left hf hc)
#print axioms CellDataV.tbounds
end
end Short2755.Primary.RootGame.Alias29.Reentry
namespace Uniform2754.ChainDetailed.Product.Columns
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.Targets (tgt33)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def Readout (k : Fin 3) (i : Fin 28) (t : ℚ × ℚ × ℚ) : Prop :=
 (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j * productL k i j 0) ≤ t.1 ∧
 (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
     Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 2) ≤ t.2.1 ∧
 (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
     Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 0) ≤ t.2.2
theorem readout_0_8 : Readout ⟨0, by decide⟩ ⟨8, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨8, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_9 : Readout ⟨0, by decide⟩ ⟨9, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨9, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_10 : Readout ⟨0, by decide⟩ ⟨10, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨10, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_11 : Readout ⟨0, by decide⟩ ⟨11, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨11, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_12 : Readout ⟨0, by decide⟩ ⟨12, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨12, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_13 : Readout ⟨0, by decide⟩ ⟨13, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨13, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_14 : Readout ⟨0, by decide⟩ ⟨14, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨14, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_15 : Readout ⟨0, by decide⟩ ⟨15, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨15, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_16 : Readout ⟨0, by decide⟩ ⟨16, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨16, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_17 : Readout ⟨0, by decide⟩ ⟨17, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨17, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_18 : Readout ⟨0, by decide⟩ ⟨18, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨18, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_19 : Readout ⟨0, by decide⟩ ⟨19, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨19, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_20 : Readout ⟨0, by decide⟩ ⟨20, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨20, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_21 : Readout ⟨0, by decide⟩ ⟨21, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨21, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_22 : Readout ⟨0, by decide⟩ ⟨22, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨22, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_23 : Readout ⟨0, by decide⟩ ⟨23, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨23, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_24 : Readout ⟨0, by decide⟩ ⟨24, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨24, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_25 : Readout ⟨0, by decide⟩ ⟨25, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨25, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_0_26 : Readout ⟨0, by decide⟩ ⟨26, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨26, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_11 : Readout ⟨1, by decide⟩ ⟨11, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨11, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_12 : Readout ⟨1, by decide⟩ ⟨12, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨12, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_13 : Readout ⟨1, by decide⟩ ⟨13, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨13, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_14 : Readout ⟨1, by decide⟩ ⟨14, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨14, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_15 : Readout ⟨1, by decide⟩ ⟨15, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨15, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_16 : Readout ⟨1, by decide⟩ ⟨16, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨16, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_17 : Readout ⟨1, by decide⟩ ⟨17, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨17, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_18 : Readout ⟨1, by decide⟩ ⟨18, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨18, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_19 : Readout ⟨1, by decide⟩ ⟨19, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨19, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_20 : Readout ⟨1, by decide⟩ ⟨20, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨20, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_21 : Readout ⟨1, by decide⟩ ⟨21, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨21, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_22 : Readout ⟨1, by decide⟩ ⟨22, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨22, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_23 : Readout ⟨1, by decide⟩ ⟨23, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨23, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout_1_24 : Readout ⟨1, by decide⟩ ⟨24, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨24, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readout (k : Fin 3) (i : Fin 28) (h : chosen k i) : Readout k i (tgt33 k i) := by
 rcases k with ⟨kv, hk⟩
 rcases i with ⟨iv, hi⟩
 unfold chosen at h
 simp only at h
 rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
 · interval_cases iv
   · exact readout_0_8
   · exact readout_0_9
   · exact readout_0_10
   · exact readout_0_11
   · exact readout_0_12
   · exact readout_0_13
   · exact readout_0_14
   · exact readout_0_15
   · exact readout_0_16
   · exact readout_0_17
   · exact readout_0_18
   · exact readout_0_19
   · exact readout_0_20
   · exact readout_0_21
   · exact readout_0_22
   · exact readout_0_23
   · exact readout_0_24
   · exact readout_0_25
   · exact readout_0_26
 · interval_cases iv
   · exact readout_1_11
   · exact readout_1_12
   · exact readout_1_13
   · exact readout_1_14
   · exact readout_1_15
   · exact readout_1_16
   · exact readout_1_17
   · exact readout_1_18
   · exact readout_1_19
   · exact readout_1_20
   · exact readout_1_21
   · exact readout_1_22
   · exact readout_1_23
   · exact readout_1_24
theorem tbounds_of_rootCostV (rc : ∀ k i, chosen k i → RootCostV k i) :
  ∀ k i, chosen k i →
    Reentry.ScalarCell.TBounds k i (tgt33 k i).1 (tgt33 k i).2.1 (tgt33 k i).2.2 := fun k i h =>
 have r := readout k i h
 (productCellDataVV2 k i (chosen_not_aligned h) (rc k i h)).tbounds r.1 r.2.1 r.2.2
#print axioms readout
#print axioms tbounds_of_rootCostV
end
end Uniform2754.ChainDetailed.Product.Columns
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
variable {Dm : Finset ShrincsGolf.Query}
 (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
 (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
 (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
 (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
 (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
 (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752)
 (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer)
 (Q : ℕ) (amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
