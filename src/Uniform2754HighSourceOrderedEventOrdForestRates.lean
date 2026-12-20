import Uniform2754HighSourceOrderedEventOrdForestDef
import Uniform2754HighSourceOrderedEventCk4
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (P : Forest.FPar)
def weight (t : ℕ) : ℚ := P.q * rowR P.u P.z t
def rowA (t : ℕ) := max ((Frow (weight P) t)⁻¹ - 1) 0
def rowB (t : ℕ) := max ((weight P t + Frow (weight P) (t+1))⁻¹ - 1) 0

theorem weight_eq (t : ℕ) : (weight P t : ℝ) = Forest.wrow P t := by
  simp only [weight,rowR,isZero, Bool.and_eq_true,Nat.ble_eq,Forest.wrow,Forest.cnt,cnt]
  split <;> simp [mul_div_assoc]

theorem Fk_eq (k : ℕ) : (Fk (weight P) k : ℝ) = Forest.Fk P k := by
  induction k with
  | zero => exact weight_eq P 46
  | succ k ih => rw [Fk, Forest.Fk, Rat.cast_pow, Rat.cast_add, ih, weight_eq]

theorem F_eq {t : ℕ} (h : t ≤ 46) : (Frow (weight P) t : ℝ) = Forest.F P t := by
  rw [Frow,if_pos h,Forest.F,Fk_eq]

theorem pp_eq {t : ℕ} (h : t ≤ 45) :
    (pp P.q (rowR P.u P.z) (Frow (weight P)) t : ℝ) = Forest.pp P t := by
  unfold pp Forest.pp
  rw [Rat.cast_div,Rat.cast_add,F_eq P (show t+1 ≤ 46 by omega)]
  rw [← weight_eq]
  rfl

private theorem guard_inv (x : ℝ) :
    max (x⁻¹ - 1) 0 = if 0 < x then max (1 / x - 1) 0 else 0 := by
  split
  · rw [one_div]
  · exact max_eq_right (sub_nonpos.mpr ((inv_nonpos.mpr (le_of_not_gt ‹¬ 0 < x›)).trans zero_le_one))

theorem rowA_eq {t : ℕ} (h : t ≤ 46) : (rowA P t : ℝ) = Forest.aa P t := by
  simp only [rowA,Rat.cast_max,Rat.cast_sub,Rat.cast_inv,Rat.cast_one,Rat.cast_zero,
    F_eq P h,Forest.aa,guard_inv]

theorem rowB_eq {t : ℕ} (h : t ≤ 45) : (rowB P t : ℝ) = Forest.bb P t := by
  simp only [rowB,Rat.cast_max,Rat.cast_sub,Rat.cast_inv,Rat.cast_one,Rat.cast_zero,
    Rat.cast_add,weight_eq,F_eq P (show t+1 ≤ 46 by omega),Forest.bb,if_pos h,guard_inv]

#print axioms rowB_eq
#print axioms rowA_eq
#print axioms pp_eq
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
