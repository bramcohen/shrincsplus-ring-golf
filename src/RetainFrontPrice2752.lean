import RetainFrontFields2752
import RetainFrontOffsets2752
import Uniform2754ChainRimStarts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.FrontPrice2752
open Reentry.Partial.Flex Finset
open Reentry.Partial.Flex.RearGeometry2752
open Reentry.Partial.Flex.Wide.History2754.Witness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem scaled (d : Fin 4) (j : ℕ) (S : Finset ℤ) (b : Bool) :
    Repeated.fee (28+d.val) j S 1 b * 1024 =
      ((if b then (if 0 ∈ S then 2^(j+1) else 2^j) else S.card * 1024 : ℕ) : ℚ) := by
  have lo : 10 ≤ 44-(28+d.val+1) := by omega
  cases b with
  | false => simp [Repeated.fee]
  | true =>
    simp only [Repeated.fee, if_true, Reentry.Partial.Flex.reused, Reentry.Partial.Flex.lag,
      Full2754.Positive.reused, Full2754.Positive.lag, min_eq_left lo,
      min_eq_left (show 9 ≤ 44-(28+d.val+1) by omega)]
    split <;> push_cast <;> ring

theorem first_ends (d : Fin 4) (j : ℕ) (hj : 0 < j) (hu : j < 8) (far b : Bool) :
    Repeated.fee (28+d.val) j (Repeated.allowed far j (key j)) 1 b * 1024 =
      RetainFrontFields2752.ends far j b := by
  rw [scaled, (first_edge hj hu far).1, RetainFrontFields2752.ends]
  simp only [(first_edge hj hu far).2]
  cases far <;> cases b <;> simp

theorem first_middle (d : Fin 4) (j : ℕ) (hj : 0 < j) (hu : j < 8) (far b : Bool) :
    Repeated.fee (28+d.val) (j+1) (Repeated.allowed far (j+1) (key j)) 1 b * 1024 =
      RetainFrontFields2752.middle far j b := by
  rw [scaled, (first_inner hj hu far).1, if_neg (first_inner hj hu far).2]
  rfl

theorem first_fee (d : Fin 4) (j : ℕ) (hj : 0 < j) (hu : j < 8) (far b : Bool) :
    firstMenu d far (key j) b * 1024 = RetainFrontFields2752.fee far j b := by
  rw [firstMenu, first_depths hj hu, RetainFrontFields2752.fee]
  split
  · rw [sum_pair (show j ≠ j+1 by omega), add_mul, first_ends d j hj hu,
        first_middle d j hj hu, Nat.cast_add]
  · rw [insert_empty_eq, sum_singleton, first_ends d j hj hu, add_zero]

theorem anchor_fee (d : Fin 4) (b : Bool) :
    anchor d b * 1024 = ((if b then 2 else 1024 : ℕ) : ℚ) := by
  rw [anchor, scaled]
  cases b <;> norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.FrontPrice2752
