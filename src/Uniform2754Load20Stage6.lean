import Uniform2754Load20Defs
namespace Alias29.Integer.Recover.Load20
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q6RRR : Tree.test a6 t6.right.right.right = true := Tree.join8 _ _
end

section
theorem q6RRL : Tree.test a6 t6.right.right.left = true := Tree.join8 _ _
end

section
theorem q6RLR : Tree.test a6 t6.right.left.right = true := Tree.join8 _ _
end

section
theorem q6RLL : Tree.test a6 t6.right.left.left = true := Tree.join8 _ _
end

section
theorem q6LRR : Tree.test a6 t6.left.right.right = true := Tree.join8 _ _
end

section
theorem q6LRL : Tree.test a6 t6.left.right.left = true := Tree.join8 _ _
end

section
theorem q6LLR : Tree.test a6 t6.left.left.right = true := Tree.join8 _ _
end

section
theorem q6LLL : Tree.test a6 t6.left.left.left = true := Tree.join8 _ _
end

theorem q6 : Tree.test a6 t6 = true := Tree.join8p _ _ q6LLL q6LLR q6LRL q6LRR q6RLL q6RLR q6RRL q6RRR
end Alias29.Integer.Recover.Load20
