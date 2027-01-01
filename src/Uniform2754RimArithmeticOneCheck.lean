import Uniform2754RimArithmeticOne
import Uniform2754RimArithmeticEndExact78Share2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
set_option maxHeartbeats 14000000
set_option maxRecDepth 29000

theorem one_checked : (List.range 78).all
    (fun c => decide (fast massOne 179 u v c = (get (lookup candidate78 c) 1 : ℤ))) = true := by
  decide +kernel

theorem numerator_one_checked (c : ℕ) (hc : c ≤ 77) :
    numerator c 1 = (get (lookup candidate78 c) 1 : ℤ) := by
  rw [one_eq c hc]
  exact of_decide_eq_true (List.all_eq_true.mp one_checked c (List.mem_range.mpr (by omega)))

#print axioms numerator_one_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
