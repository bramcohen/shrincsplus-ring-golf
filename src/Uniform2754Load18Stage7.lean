import Uniform2754Load18Defs
namespace Alias29.Integer.Recover.Load18
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q7RRR : Tree.test a7 t7.right.right.right = true := Tree.join8 _ _
end

section
theorem q7RRL : Tree.test a7 t7.right.right.left = true := Tree.join8 _ _
end

section
theorem q7RLR : Tree.test a7 t7.right.left.right = true := Tree.join8 _ _
end

section
theorem q7RLL : Tree.test a7 t7.right.left.left = true := Tree.join8 _ _
end

section
theorem q7LRR : Tree.test a7 t7.left.right.right = true := Tree.join8 _ _
end

section
theorem q7LRL : Tree.test a7 t7.left.right.left = true := Tree.join8 _ _
end

section
theorem q7LLR : Tree.test a7 t7.left.left.right = true := Tree.join8 _ _
end

section
theorem q7LLL : Tree.test a7 t7.left.left.left = true := Tree.join8 _ _
end

theorem q7 : Tree.test a7 t7 = true := Tree.join8p _ _ q7LLL q7LLR q7LRL q7LRR q7RLL q7RLR q7RRL q7RRR
end Alias29.Integer.Recover.Load18
