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
theorem readoutEq_0_8 :
 (∑ j : Fin 9, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 9 j * productL ⟨0, by decide⟩ ⟨8, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨8, by decide⟩).1 ∧
 (∑ j : Fin 9, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 9 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨8, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨8, by decide⟩).2.1 ∧
 (∑ j : Fin 9, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 9 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨8, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨8, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_8 : Readout ⟨0, by decide⟩ ⟨8, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨8, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_9 :
 (∑ j : Fin 10, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 10 j * productL ⟨0, by decide⟩ ⟨9, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨9, by decide⟩).1 ∧
 (∑ j : Fin 10, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 10 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨9, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨9, by decide⟩).2.1 ∧
 (∑ j : Fin 10, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 10 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨9, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨9, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_9 : Readout ⟨0, by decide⟩ ⟨9, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨9, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_10 :
 (∑ j : Fin 11, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 11 j * productL ⟨0, by decide⟩ ⟨10, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨10, by decide⟩).1 ∧
 (∑ j : Fin 11, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 11 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨10, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨10, by decide⟩).2.1 ∧
 (∑ j : Fin 11, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 11 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨10, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨10, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨10, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_10 : Readout ⟨0, by decide⟩ ⟨10, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨10, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_11 :
 (∑ j : Fin 12, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 12 j * productL ⟨0, by decide⟩ ⟨11, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨11, by decide⟩).1 ∧
 (∑ j : Fin 12, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 12 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨11, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨11, by decide⟩).2.1 ∧
 (∑ j : Fin 12, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 12 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨11, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨11, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨11, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_11 : Readout ⟨0, by decide⟩ ⟨11, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨11, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_12 :
 (∑ j : Fin 13, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 13 j * productL ⟨0, by decide⟩ ⟨12, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨12, by decide⟩).1 ∧
 (∑ j : Fin 13, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 13 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨12, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨12, by decide⟩).2.1 ∧
 (∑ j : Fin 13, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 13 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨12, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨12, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_12 : Readout ⟨0, by decide⟩ ⟨12, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨12, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_13 :
 (∑ j : Fin 14, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 14 j * productL ⟨0, by decide⟩ ⟨13, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨13, by decide⟩).1 ∧
 (∑ j : Fin 14, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 14 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨13, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨13, by decide⟩).2.1 ∧
 (∑ j : Fin 14, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 14 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨13, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨13, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨13, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_13 : Readout ⟨0, by decide⟩ ⟨13, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨13, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_14 :
 (∑ j : Fin 15, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 15 j * productL ⟨0, by decide⟩ ⟨14, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨14, by decide⟩).1 ∧
 (∑ j : Fin 15, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 15 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨14, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨14, by decide⟩).2.1 ∧
 (∑ j : Fin 15, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 15 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨14, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨14, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨14, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_14 : Readout ⟨0, by decide⟩ ⟨14, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨14, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_15 :
 (∑ j : Fin 16, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 16 j * productL ⟨0, by decide⟩ ⟨15, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨15, by decide⟩).1 ∧
 (∑ j : Fin 16, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 16 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨15, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨15, by decide⟩).2.1 ∧
 (∑ j : Fin 16, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 16 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨15, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨15, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨15, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_15 : Readout ⟨0, by decide⟩ ⟨15, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨15, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_16 :
 (∑ j : Fin 17, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 17 j * productL ⟨0, by decide⟩ ⟨16, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨16, by decide⟩).1 ∧
 (∑ j : Fin 17, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 17 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨16, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨16, by decide⟩).2.1 ∧
 (∑ j : Fin 17, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 17 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨16, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨16, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨16, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_16 : Readout ⟨0, by decide⟩ ⟨16, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨16, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_17 :
 (∑ j : Fin 18, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 18 j * productL ⟨0, by decide⟩ ⟨17, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨17, by decide⟩).1 ∧
 (∑ j : Fin 18, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 18 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨17, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨17, by decide⟩).2.1 ∧
 (∑ j : Fin 18, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 18 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨17, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨17, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨17, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_17 : Readout ⟨0, by decide⟩ ⟨17, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨17, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_18 :
 (∑ j : Fin 19, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 19 j * productL ⟨0, by decide⟩ ⟨18, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨18, by decide⟩).1 ∧
 (∑ j : Fin 19, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 19 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨18, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨18, by decide⟩).2.1 ∧
 (∑ j : Fin 19, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 19 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨18, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨18, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨18, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_18 : Readout ⟨0, by decide⟩ ⟨18, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨18, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_19 :
 (∑ j : Fin 20, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 20 j * productL ⟨0, by decide⟩ ⟨19, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨19, by decide⟩).1 ∧
 (∑ j : Fin 20, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 20 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨19, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨19, by decide⟩).2.1 ∧
 (∑ j : Fin 20, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 20 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨19, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨19, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨19, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_19 : Readout ⟨0, by decide⟩ ⟨19, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨19, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_20 :
 (∑ j : Fin 21, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 21 j * productL ⟨0, by decide⟩ ⟨20, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨20, by decide⟩).1 ∧
 (∑ j : Fin 21, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 21 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨20, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨20, by decide⟩).2.1 ∧
 (∑ j : Fin 21, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 21 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨20, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨20, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨20, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_20 : Readout ⟨0, by decide⟩ ⟨20, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨20, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_21 :
 (∑ j : Fin 22, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 22 j * productL ⟨0, by decide⟩ ⟨21, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨21, by decide⟩).1 ∧
 (∑ j : Fin 22, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 22 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨21, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨21, by decide⟩).2.1 ∧
 (∑ j : Fin 22, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 22 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨21, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨21, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨21, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_21 : Readout ⟨0, by decide⟩ ⟨21, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨21, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_22 :
 (∑ j : Fin 23, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 23 j * productL ⟨0, by decide⟩ ⟨22, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨22, by decide⟩).1 ∧
 (∑ j : Fin 23, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 23 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨22, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨22, by decide⟩).2.1 ∧
 (∑ j : Fin 23, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 23 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨22, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨22, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨22, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_22 : Readout ⟨0, by decide⟩ ⟨22, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨22, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_23 :
 (∑ j : Fin 24, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 24 j * productL ⟨0, by decide⟩ ⟨23, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨23, by decide⟩).1 ∧
 (∑ j : Fin 24, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 24 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨23, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨23, by decide⟩).2.1 ∧
 (∑ j : Fin 24, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 24 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨23, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨23, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨23, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_23 : Readout ⟨0, by decide⟩ ⟨23, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨23, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_24 :
 (∑ j : Fin 25, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 25 j * productL ⟨0, by decide⟩ ⟨24, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨24, by decide⟩).1 ∧
 (∑ j : Fin 25, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 25 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨24, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨24, by decide⟩).2.1 ∧
 (∑ j : Fin 25, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 25 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨24, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨24, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨24, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_24 : Readout ⟨0, by decide⟩ ⟨24, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨24, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_25 :
 (∑ j : Fin 26, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 26 j * productL ⟨0, by decide⟩ ⟨25, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨25, by decide⟩).1 ∧
 (∑ j : Fin 26, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 26 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨25, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨25, by decide⟩).2.1 ∧
 (∑ j : Fin 26, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 26 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨25, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨25, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨25, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_25 : Readout ⟨0, by decide⟩ ⟨25, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨25, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_0_26 :
 (∑ j : Fin 27, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 27 j * productL ⟨0, by decide⟩ ⟨26, by decide⟩ j 0) = (tgt33 ⟨0, by decide⟩ ⟨26, by decide⟩).1 ∧
 (∑ j : Fin 27, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 27 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨26, by decide⟩ j) 2) = (tgt33 ⟨0, by decide⟩ ⟨26, by decide⟩).2.1 ∧
 (∑ j : Fin 27, CellCommon.wRoot (Event.width ⟨0, by decide⟩) 27 j * Reentry.Phi (CellCommon.aOf ⟨0, by decide⟩) (CellCommon.bOf ⟨0, by decide⟩) (productL ⟨0, by decide⟩ ⟨26, by decide⟩ j) 0) = (tgt33 ⟨0, by decide⟩ ⟨26, by decide⟩).2.2 ∧
 productL ⟨0, by decide⟩ ⟨26, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_0_26 : Readout ⟨0, by decide⟩ ⟨26, by decide⟩ (tgt33 ⟨0, by decide⟩ ⟨26, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_11 :
 (∑ j : Fin 12, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 12 j * productL ⟨1, by decide⟩ ⟨11, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨11, by decide⟩).1 ∧
 (∑ j : Fin 12, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 12 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨11, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨11, by decide⟩).2.1 ∧
 (∑ j : Fin 12, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 12 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨11, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨11, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨11, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_11 : Readout ⟨1, by decide⟩ ⟨11, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨11, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_12 :
 (∑ j : Fin 13, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 13 j * productL ⟨1, by decide⟩ ⟨12, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨12, by decide⟩).1 ∧
 (∑ j : Fin 13, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 13 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨12, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨12, by decide⟩).2.1 ∧
 (∑ j : Fin 13, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 13 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨12, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨12, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨12, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_12 : Readout ⟨1, by decide⟩ ⟨12, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨12, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_13 :
 (∑ j : Fin 14, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 14 j * productL ⟨1, by decide⟩ ⟨13, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨13, by decide⟩).1 ∧
 (∑ j : Fin 14, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 14 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨13, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨13, by decide⟩).2.1 ∧
 (∑ j : Fin 14, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 14 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨13, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨13, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨13, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_13 : Readout ⟨1, by decide⟩ ⟨13, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨13, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_14 :
 (∑ j : Fin 15, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 15 j * productL ⟨1, by decide⟩ ⟨14, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨14, by decide⟩).1 ∧
 (∑ j : Fin 15, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 15 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨14, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨14, by decide⟩).2.1 ∧
 (∑ j : Fin 15, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 15 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨14, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨14, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨14, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_14 : Readout ⟨1, by decide⟩ ⟨14, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨14, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_15 :
 (∑ j : Fin 16, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 16 j * productL ⟨1, by decide⟩ ⟨15, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨15, by decide⟩).1 ∧
 (∑ j : Fin 16, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 16 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨15, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨15, by decide⟩).2.1 ∧
 (∑ j : Fin 16, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 16 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨15, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨15, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨15, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_15 : Readout ⟨1, by decide⟩ ⟨15, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨15, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_16 :
 (∑ j : Fin 17, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 17 j * productL ⟨1, by decide⟩ ⟨16, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨16, by decide⟩).1 ∧
 (∑ j : Fin 17, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 17 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨16, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨16, by decide⟩).2.1 ∧
 (∑ j : Fin 17, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 17 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨16, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨16, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨16, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_16 : Readout ⟨1, by decide⟩ ⟨16, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨16, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_17 :
 (∑ j : Fin 18, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 18 j * productL ⟨1, by decide⟩ ⟨17, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨17, by decide⟩).1 ∧
 (∑ j : Fin 18, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 18 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨17, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨17, by decide⟩).2.1 ∧
 (∑ j : Fin 18, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 18 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨17, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨17, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨17, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_17 : Readout ⟨1, by decide⟩ ⟨17, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨17, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_18 :
 (∑ j : Fin 19, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 19 j * productL ⟨1, by decide⟩ ⟨18, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨18, by decide⟩).1 ∧
 (∑ j : Fin 19, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 19 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨18, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨18, by decide⟩).2.1 ∧
 (∑ j : Fin 19, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 19 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨18, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨18, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨18, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_18 : Readout ⟨1, by decide⟩ ⟨18, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨18, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_19 :
 (∑ j : Fin 20, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 20 j * productL ⟨1, by decide⟩ ⟨19, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨19, by decide⟩).1 ∧
 (∑ j : Fin 20, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 20 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨19, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨19, by decide⟩).2.1 ∧
 (∑ j : Fin 20, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 20 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨19, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨19, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨19, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_19 : Readout ⟨1, by decide⟩ ⟨19, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨19, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_20 :
 (∑ j : Fin 21, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 21 j * productL ⟨1, by decide⟩ ⟨20, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨20, by decide⟩).1 ∧
 (∑ j : Fin 21, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 21 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨20, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨20, by decide⟩).2.1 ∧
 (∑ j : Fin 21, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 21 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨20, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨20, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨20, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_20 : Readout ⟨1, by decide⟩ ⟨20, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨20, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_21 :
 (∑ j : Fin 22, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 22 j * productL ⟨1, by decide⟩ ⟨21, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨21, by decide⟩).1 ∧
 (∑ j : Fin 22, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 22 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨21, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨21, by decide⟩).2.1 ∧
 (∑ j : Fin 22, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 22 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨21, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨21, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨21, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_21 : Readout ⟨1, by decide⟩ ⟨21, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨21, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_22 :
 (∑ j : Fin 23, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 23 j * productL ⟨1, by decide⟩ ⟨22, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨22, by decide⟩).1 ∧
 (∑ j : Fin 23, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 23 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨22, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨22, by decide⟩).2.1 ∧
 (∑ j : Fin 23, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 23 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨22, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨22, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨22, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_22 : Readout ⟨1, by decide⟩ ⟨22, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨22, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_23 :
 (∑ j : Fin 24, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 24 j * productL ⟨1, by decide⟩ ⟨23, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨23, by decide⟩).1 ∧
 (∑ j : Fin 24, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 24 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨23, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨23, by decide⟩).2.1 ∧
 (∑ j : Fin 24, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 24 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨23, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨23, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨23, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
 decide +kernel
theorem readout_1_23 : Readout ⟨1, by decide⟩ ⟨23, by decide⟩ (tgt33 ⟨1, by decide⟩ ⟨23, by decide⟩) := by
 unfold Readout
 decide +kernel
theorem readoutEq_1_24 :
 (∑ j : Fin 25, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 25 j * productL ⟨1, by decide⟩ ⟨24, by decide⟩ j 0) = (tgt33 ⟨1, by decide⟩ ⟨24, by decide⟩).1 ∧
 (∑ j : Fin 25, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 25 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨24, by decide⟩ j) 2) = (tgt33 ⟨1, by decide⟩ ⟨24, by decide⟩).2.1 ∧
 (∑ j : Fin 25, CellCommon.wRoot (Event.width ⟨1, by decide⟩) 25 j * Reentry.Phi (CellCommon.aOf ⟨1, by decide⟩) (CellCommon.bOf ⟨1, by decide⟩) (productL ⟨1, by decide⟩ ⟨24, by decide⟩ j) 0) = (tgt33 ⟨1, by decide⟩ ⟨24, by decide⟩).2.2 ∧
 productL ⟨1, by decide⟩ ⟨24, by decide⟩ ⟨0, by decide⟩ 0 ≠ 0 := by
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
#print axioms readoutEq_0_8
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
theorem security_2752_rootCostV
  (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
  (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
  (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
  (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
  (rc : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
    _root_.Uniform2754.ChainDetailed.Product.Columns.RootCostV k i)
  (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
  (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
  (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
  (cmp : Comparison point2752
    (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
    coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
  (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
  actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
 security_2752_targets Ut Us Ub Uo coin v adv Q amount actual ft fs fb fo
  (_root_.Uniform2754.ChainDetailed.Product.Columns.tbounds_of_rootCostV rc) hM1 hH1 low hi cmp top
#print axioms security_2752_rootCostV
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
