import Uniform2754LoadComplement
import Uniform2754Load17Defs
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem w6 : Tree.test b6 z6 = true := by decide +kernel
#print axioms w6

theorem q6 : Tree.test a6 t6 = true :=
  stageTest 17 5 (by decide) (memo v5) (memo c5) z6 w6 t6
    (by apply four <;> apply four <;> decide +kernel)
#print axioms q6
theorem q6LL : Tree.test a6 t6.left.left = true := (quarters q6).1.1
#print axioms q6LL
theorem q6LR : Tree.test a6 t6.left.right = true := (quarters q6).1.2
#print axioms q6LR
theorem q6RL : Tree.test a6 t6.right.left = true := (quarters q6).2.1
#print axioms q6RL
theorem q6RR : Tree.test a6 t6.right.right = true := (quarters q6).2.2
#print axioms q6RR
end Alias29.Integer.Recover.Load17
