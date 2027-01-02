import Uniform2754Load19Defs
namespace Alias29.Integer.Recover.Load19
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 150000000
set_option maxRecDepth 75000
section
theorem q8RRR : Tree.test a8 t8.right.right.right = true := Tree.join8 _ _
end

section
theorem q8RRL : Tree.test a8 t8.right.right.left = true := Tree.join8 _ _
end

section
theorem q8RLR : Tree.test a8 t8.right.left.right = true := Tree.join8 _ _
end

section
theorem q8RLL : Tree.test a8 t8.right.left.left = true := Tree.join8 _ _
end

section
theorem q8LRR : Tree.test a8 t8.left.right.right = true := Tree.join8 _ _
end

section
theorem q8LRL : Tree.test a8 t8.left.right.left = true := Tree.join8 _ _
end

section
theorem q8LLR : Tree.test a8 t8.left.left.right = true := Tree.join8 _ _
end

section
theorem q8LLL : Tree.test a8 t8.left.left.left = true := Tree.join8 _ _
end

theorem q8 : Tree.test a8 t8 = true := Tree.join8p _ _ q8LLL q8LLR q8LRL q8LRR q8RLL q8RLR q8RRL q8RRR
end Alias29.Integer.Recover.Load19
