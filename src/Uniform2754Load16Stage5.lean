import Uniform2754Load16Defs
namespace Alias29.Integer.Recover.Load16
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q5RRR : Tree.test a5 t5.right.right.right = true := Tree.join8 _ _
end

section
theorem q5RRL : Tree.test a5 t5.right.right.left = true := Tree.join8 _ _
end

section
theorem q5RLR : Tree.test a5 t5.right.left.right = true := Tree.join8 _ _
end

section
theorem q5RLL : Tree.test a5 t5.right.left.left = true := Tree.join8 _ _
end

section
theorem q5LRR : Tree.test a5 t5.left.right.right = true := Tree.join8 _ _
end

section
theorem q5LRL : Tree.test a5 t5.left.right.left = true := Tree.join8 _ _
end

section
theorem q5LLR : Tree.test a5 t5.left.left.right = true := Tree.join8 _ _
end

section
theorem q5LLL : Tree.test a5 t5.left.left.left = true := Tree.join8 _ _
end

theorem q5 : Tree.test a5 t5 = true := Tree.join8p _ _ q5LLL q5LLR q5LRL q5LRR q5RLL q5RLR q5RRL q5RRR
end Alias29.Integer.Recover.Load16
