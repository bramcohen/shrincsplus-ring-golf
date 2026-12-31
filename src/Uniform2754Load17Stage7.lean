import Uniform2754LoadComplement
import Uniform2754Load17Defs
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem w7 : Tree.test b7 z7 = true := by decide +kernel
#print axioms w7

theorem q7 : Tree.test a7 t7 = true :=
  stageTest 17 4 (by decide) (memo v6) (memo c6) z7 w7 t7
    (by apply four <;> apply four <;> decide +kernel)
#print axioms q7
theorem q7LL : Tree.test a7 t7.left.left = true := (quarters q7).1.1
#print axioms q7LL
theorem q7LR : Tree.test a7 t7.left.right = true := (quarters q7).1.2
#print axioms q7LR
theorem q7RL : Tree.test a7 t7.right.left = true := (quarters q7).2.1
#print axioms q7RL
theorem q7RR : Tree.test a7 t7.right.right = true := (quarters q7).2.2
#print axioms q7RR
end Alias29.Integer.Recover.Load17
