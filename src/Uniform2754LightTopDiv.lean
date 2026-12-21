import Uniform2754ChainRadiusProofJointShiftLite

/-! UNTESTED. Account for the last tariff rounding once per nonzero
chosen fee, after evaluating either the basic or the grouped table. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Bands.Cohorts.Early PackedRow
noncomputable section
namespace Duty.LatePair.Joint
open MenuDP Bands.Cohorts.ChainRim.Adjusted.Tight
open MenuDP.Shift
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

theorem topDiv_upper (x R c : ℕ) (hr : 0 < R) (hc : 0 < c) :
    (topDiv x R c : ℚ) / R ≤ (x : ℚ) / c + (if topDiv x R c = 0 then 0 else 1 : ℚ) / R := by
  by_cases h : topDiv x R c = 0
  · simp only [h, Nat.cast_zero, zero_div, if_true, add_zero]
    positivity
  have bound : topDiv x R c * c ≤ x * R + c :=
    (Nat.div_mul_le_self (x * R + c - 1) c).trans (Nat.sub_le _ _)
  have cast : (topDiv x R c : ℚ) * c ≤ (x : ℚ) * R + c := by exact_mod_cast bound
  rw [if_neg h, ← sub_le_iff_le_add, ← sub_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hc)]
  rw [sub_mul, one_mul]
  exact sub_le_iff_le_add.mpr cast

def chosenNumerator (n : ℕ) (d : Fin 4) (m : Mask) (f : ℕ) : Tariffs :=
  fun b s A p t bit D k =>
    if f = 0 then directTable (2^500) n d m s b A p t bit D k
    else directTableG f (2^500) n d m s b A p t bit D k

theorem chosenFees_upper (R n : ℕ) (d : Fin 4) (m : Mask) (f b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) (hr : 0 < R) :
    (chosenFees R n d m f b s A p t bit D k : ℚ) / R ≤
      (chosenNumerator n d m f b s A p t bit D k : ℚ) / common (2^500) n +
        (if chosenFees R n d m f b s A p t bit D k = 0 then 0 else 1 : ℚ) / R := by
  have hc : 0 < common (2^500) n := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  have eq : chosenFees R n d m f b s A p t bit D k =
      topDiv (chosenNumerator n d m f b s A p t bit D k) R (common (2^500) n) := by
    by_cases hf : f = 0
    · rw [chosenFees, if_pos hf, chosenNumerator, if_pos hf] <;> rfl
    · rw [chosenFees, if_neg hf, chosenNumerator, if_neg hf] <;> rfl
  rw [eq]
  exact topDiv_upper _ R _ hr hc

#print axioms topDiv_upper
#print axioms chosenFees_upper
/-- Apply the correction to the pre-rounding upper bound, before
multiplying by any lane weights. A zero input incurs no charge. -/
theorem topDiv_pre (x R c : ℕ) (hr : 0 < R) (hc : 0 < c) (v : ℚ)
    (hv : (x : ℚ) / c ≤ v) :
    (topDiv x R c : ℚ) / R ≤ if 0 < v then v + 1 / R else 0 := by
  split
  · refine (topDiv_upper x R c hr hc).trans (add_le_add hv ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    split <;> norm_num
  · rename_i h
    have hx : (x : ℚ) / c = 0 := le_antisymm (hv.trans (le_of_not_gt h)) (by positivity)
    have nz : (c : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hc)
    have x0 : x = 0 := Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right nz)
    have z : topDiv x R c = 0 := by
      rw [x0, topDiv, zero_mul, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    simp [z]

theorem chosenFees_pre (R n : ℕ) (d : Fin 4) (m : Mask) (f b s A p t : ℕ)
    (bit : Bool) (D k : ℕ) (hr : 0 < R) (v : ℚ)
    (hv : (chosenNumerator n d m f b s A p t bit D k : ℚ) / common (2^500) n ≤ v) :
    (chosenFees R n d m f b s A p t bit D k : ℚ) / R ≤
      if 0 < v then v + 1 / R else 0 := by
  have hc : 0 < common (2^500) n := by
    unfold common Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.denominator MenuDP.precision
    positivity
  have eq : chosenFees R n d m f b s A p t bit D k =
      topDiv (chosenNumerator n d m f b s A p t bit D k) R (common (2^500) n) := by
    by_cases hf : f = 0
    · rw [chosenFees, if_pos hf, chosenNumerator, if_pos hf] <;> rfl
    · rw [chosenFees, if_neg hf, chosenNumerator, if_neg hf] <;> rfl
  rw [eq]
  exact topDiv_pre _ R _ hr hc v hv

#print axioms topDiv_pre
#print axioms chosenFees_pre
end Duty.LatePair.Joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
