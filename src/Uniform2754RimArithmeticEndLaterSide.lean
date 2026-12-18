import Uniform2754RimArithmeticEndSideBlock
import Uniform2754RimArithmeticEndSide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open SideTwo Pool
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem side02_checked : compute cache = 0x0 := by decide +kernel

theorem side02L : later (0,1) 0 2 = 0x0 :=
  (side_eq cache (0,1) left_mass left_cost).trans side02_checked

theorem side02R : later (1,0) 0 2 = 0x0 :=
  (side_eq cache (1,0) right_mass right_cost).trans side02_checked

#print axioms side02L
#print axioms side02R
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
