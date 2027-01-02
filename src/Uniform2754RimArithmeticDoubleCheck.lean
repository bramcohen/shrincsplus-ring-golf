import Uniform2754RimArithmeticDouble
import Uniform2754RimArithmeticSide
import Uniform2754RimArithmeticEndExact78Share2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 16000000
set_option maxRecDepth 29000

theorem two_checked : (List.range 77).all
    (fun c => decide (second 179 u v w side c = (get (lookup candidate78 c) 2 : ℤ))) = true := by
  decide +kernel

theorem numerator_two_checked (c : ℕ) (hc : c ≤ 76) :
    numerator c 2 = (get (lookup candidate78 c) 2 : ℤ) := by
  have e : second 179 u v w side c = (get (lookup candidate78 c) 2 : ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp two_checked c (List.mem_range.mpr (by omega)))
  exact (second_eq (hs:=[9,8,7,6]) quadFront_early 179 later (centerStep centerGuard)
    later_zero u v w side u_eq v_later w_eq (side_eq sideFront_left)
      (side_eq sideFront_right) c hc).symm.trans e

#print axioms numerator_two_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
