import Uniform2754LoadComplement
import Uniform2754Load21Defs
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem w4 : Tree.test b4 z4 = true := by decide +kernel
#print axioms w4

theorem q4 : Tree.test a4 t4 = true :=
  stageTest 21 7 (by decide) (memo v3) (memo c3) z4 w4 t4
    (by apply four <;> apply four <;> decide +kernel)
#print axioms q4
theorem q4LL : Tree.test a4 t4.left.left = true := (quarters q4).1.1
#print axioms q4LL
theorem q4LR : Tree.test a4 t4.left.right = true := (quarters q4).1.2
#print axioms q4LR
theorem q4RL : Tree.test a4 t4.right.left = true := (quarters q4).2.1
#print axioms q4RL
theorem q4RR : Tree.test a4 t4.right.right = true := (quarters q4).2.2
#print axioms q4RR
end Alias29.Integer.Recover.Load21
