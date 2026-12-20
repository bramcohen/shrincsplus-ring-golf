import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Transport excess charges to a chosen family in the same group.
A charge that fits its own column stays there in full. The only estimate
required for each receiving column is on the excess of the other rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
noncomputable section
variable {ι : Type} [DecidableEq ι] (J cap : ι → ℝ) (dest : ι → ι)

def excess (y : ι) := max (J y - cap y) 0

def W (y z : ι) :=
  (if z = y then min (J y) (cap y) else 0) +
  (if z = dest y then excess J cap y else 0)

omit [DecidableEq ι] in
theorem balance (y : ι) : min (J y) (cap y) + excess J cap y = J y := by
  unfold excess
  rcases le_total (J y) (cap y) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]

theorem nonneg (y z : ι) (hy : 0 ≤ J y) (hc : 0 ≤ cap y) : 0 ≤ W J cap dest y z := by
  unfold W excess
  apply add_nonneg
  · split <;> first | exact le_min hy hc | exact le_rfl
  · split <;> first | exact le_max_right _ _ | exact le_rfl

variable {S : Finset ι}

theorem row {y : ι} (hy : y ∈ S) (hd : dest y ∈ S) :
    ∑ z ∈ S, W J cap dest y z = J y := by
  simp [W,sum_add_distrib,sum_ite_eq',hy,hd,balance]

theorem column {z : ι} (hz : z ∈ S) :
    ∑ y ∈ S, W J cap dest y z = min (J z) (cap z) +
      ∑ y ∈ S.filter (fun y => dest y = z), excess J cap y := by
  simp only [W,sum_add_distrib,sum_filter,eq_comm (a := z)]
  simp [sum_ite_eq',hz]

theorem col_le {z : ι} (hz : z ∈ S)
    (h : ∑ y ∈ S.filter (fun y => dest y = z), excess J cap y ≤ max (cap z - J z) 0) :
    ∑ y ∈ S, W J cap dest y z ≤ cap z := by
  rw [column J cap dest hz]
  apply (add_le_add_right h _).trans
  rw [min_comm]
  exact (balance cap J z).le

theorem anchor {z : ι} (hz : z ∈ S) (hj : J z ≤ cap z)
    (h : ∑ y ∈ S.erase z, excess J cap y ≤ cap z - J z) (x : ι) (hx : x ∈ S) :
    ∑ y ∈ S, W J cap (fun _ => z) y x ≤ cap x := by
  apply col_le _ _ _ hx
  by_cases he : z = x
  · subst x
    have he0 : excess J cap z = 0 := max_eq_right (sub_nonpos.mpr hj)
    simpa [← sum_erase_add _ _ hz,he0,max_eq_left (sub_nonneg.mpr hj)] using h
  · simp [he]

#print axioms row
#print axioms anchor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
