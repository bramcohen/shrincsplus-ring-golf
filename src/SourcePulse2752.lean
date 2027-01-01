import SourceFront2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

theorem pulseSum (c y A B C : ℕ) (hc : 6 ≤ c) :
    contracted c y A B C = 8^(A+B+C) * (if y = 0 then 2^74 else 0) := by
  have vanish (u v w : ℕ) (h : y+u+v+w ≠ 0) :
      coefficient c y A B C u v w = 0 := by
    simp [coefficient,priceTick,hc,h]
  unfold contracted
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · rw [Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [coefficient,priceTick,hc]
      · intro w _ hw
        exact vanish _ _ _ (by omega)
    · intro v _ hv
      exact Finset.sum_eq_zero fun w _ => vanish _ _ w (by omega)
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => vanish u v w (by omega)

theorem pulseScaled (c h y B C : ℕ) (hc : 6 ≤ c) (hh : c ≤ h) :
    contracted c y (h-c) B C * 8^c =
      8^(h+B+C) * (if y = 0 then 2^74 else 0) := by
  rw [pulseSum _ _ _ _ _ hc,mul_right_comm,← pow_add,
    show h-c+B+C+c = h+B+C by omega]

theorem pulseCell (F : RawFee) (q K j b c p l : ℕ) (hc : 6 ≤ c) (hh : c ≤ j+b) :
    cellNat F q K j b c p l = cellNat F q K j b 6 p l := by
  simp only [cellNat,mul_assoc]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc (contracted c y _ _ _),← mul_assoc (contracted 6 y _ _ _),
    pulseScaled c (j+b) _ _ _ hc hh,pulseScaled 6 (j+b) _ _ _ le_rfl (hc.trans hh)]

#print axioms pulseSum
#print axioms pulseScaled
#print axioms pulseCell
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
