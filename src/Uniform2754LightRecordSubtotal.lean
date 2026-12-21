import Uniform2754ChainRadiusProofJointShiftLightTotal

/-! UNTESTED. Width alignment of the record bridge: if the width-i ticket sum of stage p is bounded by `X i`, the public
`subtotal` is bounded by `10^6 * sum_i commonPrice i t * unitCap i * X i`, the weight w_i of the exact records
(`Load.commonPrice i t * Load.unitCap i * 10^6`).  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open scoped Classical
noncomputable section

theorem subtotal_le_records (D : Books) (H : Thresholds) (t : Fin 28) (p : ℕ) (X : Fin 3 → ℚ)
    (h : ∀ i, ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p ≤ X i) :
    Reuse.Later.subtotal D H t p ≤
      if t.val+1 ≤ 2 then 0 else
        (∑ i : Fin 3, (Load.commonPrice i t * Load.unitCap i * 10^6) * X i) := by
  unfold Reuse.Later.subtotal
  split_ifs
  · exact le_rfl
  have cp : ∀ i : Fin 3, 0 ≤ Load.commonPrice i t := fun i => by
    unfold Load.commonPrice Load.common; positivity
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  have k : Load.unitCap i * ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p ≤
      Load.unitCap i * X i := mul_le_mul_of_nonneg_left (h i) (Load.capPos i).le
  have k2 := mul_le_mul_of_nonneg_left k (cp i)
  nlinarith [k2]

#print axioms subtotal_le_records
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

/-! UNTESTED. Load level: `Later.entire` and `subtotal_le_records` combine into the weighted record bound on the
load value M, for a load t with t+1 > 2, with record bounds `R i p` for each ticket index p < 8 and width i. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open scoped Classical
noncomputable section

theorem measured_le_records (D : Books) (H : Thresholds) (t : Fin 28) (ht : 2 < t.val + 1) (M : ℚ)
    (hM : M ≤ ∑ p ∈ range 8, Reuse.Later.subtotal D H t p) (R : Fin 3 → ℕ → ℚ)
    (hR : ∀ i : Fin 3, ∀ p < 8,
      ∑ d : Fin 4, finalTicket D gridUnit i (t.val+1) (H i t).1 (H i t).2 d p ≤ R i p) :
    M ≤ ∑ p ∈ range 8, ∑ i : Fin 3, (Load.commonPrice i t * Load.unitCap i * 10^6) * R i p :=
  hM.trans (sum_le_sum fun p hp => by
    have := subtotal_le_records D H t p (fun i => R i p) (fun i => hR i p (mem_range.1 hp))
    rw [if_neg (show ¬ (t.val + 1 ≤ 2) by omega)] at this
    exact this)

#print axioms measured_le_records
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
