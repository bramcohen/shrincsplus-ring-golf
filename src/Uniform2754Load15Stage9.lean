import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q9LLL : Tree.test a9 t9.left.left.left = true := by decide +kernel
theorem q9LLR : Tree.test a9 t9.left.left.right = true := by decide +kernel
theorem q9LL : Tree.test a9 t9.left.left = true := Tree.join _ t9.left.left q9LLL q9LLR
theorem q9LRL : Tree.test a9 t9.left.right.left = true := by decide +kernel
theorem q9LRR : Tree.test a9 t9.left.right.right = true := by decide +kernel
theorem q9LR : Tree.test a9 t9.left.right = true := Tree.join _ t9.left.right q9LRL q9LRR
theorem q9L : Tree.test a9 t9.left = true := Tree.join _ t9.left q9LL q9LR
theorem q9RLL : Tree.test a9 t9.right.left.left = true := by decide +kernel
theorem q9RLR : Tree.test a9 t9.right.left.right = true := by decide +kernel
theorem q9RL : Tree.test a9 t9.right.left = true := Tree.join _ t9.right.left q9RLL q9RLR
theorem q9RRL : Tree.test a9 t9.right.right.left = true := by decide +kernel
theorem q9RRR : Tree.test a9 t9.right.right.right = true := by decide +kernel
theorem q9RR : Tree.test a9 t9.right.right = true := Tree.join _ t9.right.right q9RRL q9RRR
theorem q9R : Tree.test a9 t9.right = true := Tree.join _ t9.right q9RL q9RR
theorem q9 : Tree.test a9 t9 = true := Tree.join _ t9 q9L q9R

end Alias29.Integer.Recover.Load15
