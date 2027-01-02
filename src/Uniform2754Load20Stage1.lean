import Uniform2754Load20Defs
namespace Alias29.Integer.Recover.Load20
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q1RRR : Tree.test a1 t1.right.right.right = true := Tree.join8 _ _
end

section
theorem q1RRL : Tree.test a1 t1.right.right.left = true := Tree.join8 _ _
end

section
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.join8 _ _
end

section
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.join8 _ _
end

section
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.join8 _ _
end

section
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.join8 _ _
end

section
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.join8 _ _
end

section
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.join8 _ _
end

theorem q1 : Tree.test a1 t1 = true := Tree.join8p _ _ q1LLL q1LLR q1LRL q1LRR q1RLL q1RLR q1RRL q1RRR
end Alias29.Integer.Recover.Load20
