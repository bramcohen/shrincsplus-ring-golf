import Uniform2754Load15Defs
namespace Alias29.Integer.Recover.Load15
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
theorem q1RR : Tree.test a1 t1.right.right = true := Tree.join _ t1.right.right q1RRL q1RRR
end

section
theorem q1RLR : Tree.test a1 t1.right.left.right = true := Tree.join8 _ _
end

section
theorem q1RLL : Tree.test a1 t1.right.left.left = true := Tree.join8 _ _
end

section
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
end

section
theorem q1LRR : Tree.test a1 t1.left.right.right = true := Tree.join8 _ _
end

section
theorem q1LRL : Tree.test a1 t1.left.right.left = true := Tree.join8 _ _
end

section
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
end

section
theorem q1LLR : Tree.test a1 t1.left.left.right = true := Tree.join8 _ _
end

section
theorem q1LLL : Tree.test a1 t1.left.left.left = true := Tree.join8 _ _
end

section
theorem q1LL : Tree.test a1 t1.left.left = true := Tree.join _ t1.left.left q1LLL q1LLR
end

theorem q1 : Tree.test a1 t1 = true := Tree.join4 _ _ q1LL q1LR q1RL q1RR
end Alias29.Integer.Recover.Load15
