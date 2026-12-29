import RetainRearFields2752
import RetainRearBands2752
import Uniform2754ChainRimFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.RearUnits2752
open Reentry.Partial.Flex
open Reentry.Partial.Flex.RearGeometry2752
open Reentry.Partial.Flex.Wide.History2754.Witness
open RetainRearFields2752 (edgeFee innerFee)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem rate (j l : ℕ) (hl : l ≤ 10) :
    (1 : ℚ) * (2^j / 2^l) * 1024 = ((2^(10+j-l) : ℕ) : ℚ) := by
  push_cast
  rw [one_mul, div_mul_eq_mul_div, div_eq_iff (by positivity), ← pow_add,
      Nat.sub_add_cancel (show l ≤ 10+j by omega), pow_add, mul_comm]
  norm_num

theorem edge_eq (d : Fin 4) (j : ℕ) (hj : j < 8) (b : Bool) :
    lateUnit (RearGeometry2752.edge d j hj) b * 1024 = edgeFee d.val j b := by
  have h : 0 ∈ options 8 j ((half j).toNat-2) := by
    rw [endpoints j hj.le]
    simp
  cases b with
  | false =>
    simp only [lateUnit, RearGeometry2752.edge, key, Repeated.fee, Bool.false_eq_true, if_false, mul_one,
      endpoint_count j hj.le, edgeFee]
    push_cast
    <;> rfl
  | true =>
    simp only [lateUnit, RearGeometry2752.edge, key, Repeated.fee, if_true, h, Reentry.Partial.Flex.reused, Reentry.Partial.Flex.lag, edgeFee,
      show 44-(32+d.val+1) = 11-d.val by omega]
    exact rate _ _ (by omega)

theorem inside_eq (d : Fin 4) (j : ℕ) (hj : j < 8) (b : Bool) :
    lateUnit (inside d j hj) b * 1024 = innerFee d.val j b := by
  have h : 0 ∉ options 8 (j+1) ((half j).toNat-2) := by
    rw [RearGeometry2752.interior j hj]
    simp
  cases b with
  | false =>
    simp only [lateUnit, inside, key, Repeated.fee, Bool.false_eq_true, if_false, mul_one,
      interior_count j hj, innerFee, Nat.cast_mul, Nat.cast_ofNat]
  | true =>
    simp only [lateUnit, inside, key, Repeated.fee, if_true, if_neg h, Full2754.Positive.reused,
      Full2754.Positive.lag, innerFee, show 44-(32+d.val+1) = 11-d.val by omega]
    exact rate _ _ (by omega)

theorem slot_eq (w : ℕ) (t : Wide.Ticket) :
    slotUnits w t = RetainRearFields2752.units w t.d.val t.j := rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.RearUnits2752
