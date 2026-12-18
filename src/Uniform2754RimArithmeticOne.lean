import Uniform2754RimArithmeticOneStep
import Uniform2754RimArithmeticDefOne
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

theorem mass_eq (c i : ℕ) (hc : c ≤ 77) : massOne c i = aggregate massPatterns 1 c i :=
  massOne_pool c i hc

theorem v_checked : (List.range 78).all
    (fun i => decide (fast massOne 56 g0 g1 i = v i)) = true := by decide +kernel

theorem v_eq (i : ℕ) (hi : i ≤ 77) : v i =
    step (aggregate massPatterns 0) (aggregate costPatterns 0) (aggregate massPatterns 1)
      56 centerGuard (fun i => guards (0,0) i 1) i := by
  have e : fast massOne 56 g0 g1 i = v i :=
    of_decide_eq_true (List.all_eq_true.mp v_checked i (List.mem_range.mpr (by omega)))
  exact e.symm.trans (fast_eq _ mass_eq 56 _ _ _ _
    (fun j hj => (centerGuard_eq j hj).symm) (fun j hj => (oneGuard_eq j hj).symm) i hi)

theorem v_later (i : ℕ) (hi : i ≤ 77) : v i = later (0,0) i 1 :=
  (v_eq i hi).trans (block_one (hs:=[5,4,3,2]) front_late 56 _ _ guards_center i).symm

theorem one_eq (c : ℕ) (hc : c ≤ 77) : numerator c 1 = fast massOne 179 u v c :=
  (numerator_one c).trans (fast_eq _ mass_eq 179 _ _ _ _ u_eq v_eq c hc).symm

#print axioms one_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
