import Uniform2754Load19Defs
namespace Alias29.Integer.Recover.Load19
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q2RRR : Tree.test a2 t2.right.right.right = true := Tree.join8 _ _
end

section
theorem q2RRL : Tree.test a2 t2.right.right.left = true := Tree.join8 _ _
end

section
theorem q2RLR : Tree.test a2 t2.right.left.right = true := Tree.join8 _ _
end

section
theorem q2RLL : Tree.test a2 t2.right.left.left = true := Tree.join8 _ _
end

section
theorem q2LRR : Tree.test a2 t2.left.right.right = true := Tree.join8 _ _
end

section
theorem q2LRL : Tree.test a2 t2.left.right.left = true := Tree.join8 _ _
end

section
theorem q2LLR : Tree.test a2 t2.left.left.right = true := Tree.join8 _ _
end

section
theorem q2LLL : Tree.test a2 t2.left.left.left = true := Tree.join8 _ _
end

theorem q2 : Tree.test a2 t2 = true := Tree.join8p _ _ q2LLL q2LLR q2LRL q2LRR q2RLL q2RLR q2RRL q2RRR
end Alias29.Integer.Recover.Load19
