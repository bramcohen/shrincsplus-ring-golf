import Uniform2754Load16Defs
namespace Alias29.Integer.Recover.Load16
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q3RRR : Tree.test a3 t3.right.right.right = true := Tree.join8 _ _
end

section
theorem q3RRL : Tree.test a3 t3.right.right.left = true := Tree.join8 _ _
end

section
theorem q3RLR : Tree.test a3 t3.right.left.right = true := Tree.join8 _ _
end

section
theorem q3RLL : Tree.test a3 t3.right.left.left = true := Tree.join8 _ _
end

section
theorem q3LRR : Tree.test a3 t3.left.right.right = true := Tree.join8 _ _
end

section
theorem q3LRL : Tree.test a3 t3.left.right.left = true := Tree.join8 _ _
end

section
theorem q3LLR : Tree.test a3 t3.left.left.right = true := Tree.join8 _ _
end

section
theorem q3LLL : Tree.test a3 t3.left.left.left = true := Tree.join8 _ _
end

theorem q3 : Tree.test a3 t3 = true := Tree.join8p _ _ q3LLL q3LLR q3LRL q3LRR q3RLL q3RLR q3RRL q3RRR
end Alias29.Integer.Recover.Load16
