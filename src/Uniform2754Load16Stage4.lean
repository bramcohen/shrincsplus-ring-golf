import Uniform2754Load16Defs
namespace Alias29.Integer.Recover.Load16
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q4RRR : Tree.test a4 t4.right.right.right = true := Tree.join8 _ _
end

section
theorem q4RRL : Tree.test a4 t4.right.right.left = true := Tree.join8 _ _
end

section
theorem q4RLR : Tree.test a4 t4.right.left.right = true := Tree.join8 _ _
end

section
theorem q4RLL : Tree.test a4 t4.right.left.left = true := Tree.join8 _ _
end

section
theorem q4LRR : Tree.test a4 t4.left.right.right = true := Tree.join8 _ _
end

section
theorem q4LRL : Tree.test a4 t4.left.right.left = true := Tree.join8 _ _
end

section
theorem q4LLR : Tree.test a4 t4.left.left.right = true := Tree.join8 _ _
end

section
theorem q4LLL : Tree.test a4 t4.left.left.left = true := Tree.join8 _ _
end

theorem q4 : Tree.test a4 t4 = true := Tree.join8p _ _ q4LLL q4LLR q4LRL q4LRR q4RLL q4RLR q4RRL q4RRR
end Alias29.Integer.Recover.Load16
