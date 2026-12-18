import Uniform2754RimArithmeticOneStep
import Uniform2754RimArithmeticScale

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- The checked later-stage center column. -/
def centerSmall (i : ℕ) : ℤ := Linear.u i

theorem laterCenter03 (v : Cut) (i : ℕ) (hi : i ≤ 3) : later v i 0 = centerSmall i :=
  (center_block [5,4,3,2] rfl 56 guards centerGuard guards_center v i).trans
    (Linear.u_eq i (by omega)).symm

theorem laterZero01 (v : Cut) : later v 0 1 = 0 :=
  (tiny_block tiny_guards [5,4,3,2] 56 rfl v).2.1

#print axioms laterCenter03
#print axioms laterZero01
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
