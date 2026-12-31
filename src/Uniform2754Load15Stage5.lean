import Uniform2754LoadComplement
import Uniform2754Load15Defs
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem w5 : Tree.test b5 z5 = true := by decide +kernel
#print axioms w5

theorem q5 : Tree.test a5 t5 = true :=
  stageTest 15 6 (by decide) (memo v4) (memo c4) z5 w5 t5
    (by apply four <;> apply four <;> decide +kernel)
#print axioms q5
theorem q5LL : Tree.test a5 t5.left.left = true := (quarters q5).1.1
#print axioms q5LL
theorem q5LR : Tree.test a5 t5.left.right = true := (quarters q5).1.2
#print axioms q5LR
theorem q5RL : Tree.test a5 t5.right.left = true := (quarters q5).2.1
#print axioms q5RL
theorem q5RR : Tree.test a5 t5.right.right = true := (quarters q5).2.2
#print axioms q5RR
end Alias29.Integer.Recover.Load15
