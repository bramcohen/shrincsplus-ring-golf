import Uniform2754LoadComplement
import Uniform2754Load19Defs
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem w8 : Tree.test b8 z8 = true := by decide +kernel
#print axioms w8

theorem q8 : Tree.test a8 t8 = true :=
  stageTest 19 3 (by decide) (memo v7) (memo c7) z8 w8 t8
    (by apply four <;> apply four <;> decide +kernel)
#print axioms q8
theorem q8LL : Tree.test a8 t8.left.left = true := (quarters q8).1.1
#print axioms q8LL
theorem q8LR : Tree.test a8 t8.left.right = true := (quarters q8).1.2
#print axioms q8LR
theorem q8RL : Tree.test a8 t8.right.left = true := (quarters q8).2.1
#print axioms q8RL
theorem q8RR : Tree.test a8 t8.right.right = true := (quarters q8).2.2
#print axioms q8RR
end Alias29.Integer.Recover.Load19
