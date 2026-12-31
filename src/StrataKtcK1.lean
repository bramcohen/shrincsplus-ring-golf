import Alias29Check08B
-- measurement only, never merge: StrataKtcK1 cee444f0a
set_option debug.skipKernelTC true
section
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z2 := fetch data 3
theorem w2 : Tree.test b2 z2 = true := by decide +kernel
def v2 := Tree.read b2 z2
theorem V2 : v2 = uniform 16 8 2 := cached _ _ _ w2 B2
def t2 := fetch data 4
theorem q2LLL : Tree.test a2 t2.left.left.left = true := by decide +kernel
theorem q2LLR : Tree.test a2 t2.left.left.right = true := by decide +kernel
theorem q2LL : Tree.test a2 t2.left.left = true := Tree.join _ t2.left.left q2LLL q2LLR
theorem q2LRL : Tree.test a2 t2.left.right.left = true := by decide +kernel
theorem q2LRR : Tree.test a2 t2.left.right.right = true := by decide +kernel
theorem q2LR : Tree.test a2 t2.left.right = true := Tree.join _ t2.left.right q2LRL q2LRR
theorem q2L : Tree.test a2 t2.left = true := Tree.join _ t2.left q2LL q2LR
theorem q2RLL : Tree.test a2 t2.right.left.left = true := by decide +kernel
theorem q2RLR : Tree.test a2 t2.right.left.right = true := by decide +kernel
theorem q2RL : Tree.test a2 t2.right.left = true := Tree.join _ t2.right.left q2RLL q2RLR
theorem q2RRL : Tree.test a2 t2.right.right.left = true := by decide +kernel
theorem q2RRR : Tree.test a2 t2.right.right.right = true := by decide +kernel
theorem q2RR : Tree.test a2 t2.right.right = true := Tree.join _ t2.right.right q2RRL q2RRR
theorem q2R : Tree.test a2 t2.right = true := Tree.join _ t2.right q2RL q2RR
theorem q2 : Tree.test a2 t2 = true := Tree.join _ t2 q2L q2R
def c2 := Tree.read a2 t2
theorem C2 : c2 = phase 16 8 2 := cached _ _ _ q2 A2
def a3 := uncached 16 8 2 v2 c2
theorem A3 : a3 = phase 16 8 3 := phaseNext 16 8 2 _ _ V2 C2
def b3 := fun k => broad 16 8 8 k (memo v2)
theorem B3 : b3 = uniform 16 8 3 := by unfold b3; rw [V2];rfl
def z3 := fetch data 5
theorem w3 : Tree.test b3 z3 = true := by decide +kernel
def v3 := Tree.read b3 z3
theorem V3 : v3 = uniform 16 8 3 := cached _ _ _ w3 B3
def t3 := fetch data 6
theorem q3LLL : Tree.test a3 t3.left.left.left = true := by decide +kernel
theorem q3LLR : Tree.test a3 t3.left.left.right = true := by decide +kernel
theorem q3LL : Tree.test a3 t3.left.left = true := Tree.join _ t3.left.left q3LLL q3LLR
theorem q3LRL : Tree.test a3 t3.left.right.left = true := by decide +kernel
theorem q3LRR : Tree.test a3 t3.left.right.right = true := by decide +kernel
theorem q3LR : Tree.test a3 t3.left.right = true := Tree.join _ t3.left.right q3LRL q3LRR
theorem q3L : Tree.test a3 t3.left = true := Tree.join _ t3.left q3LL q3LR
theorem q3RLL : Tree.test a3 t3.right.left.left = true := by decide +kernel
theorem q3RLR : Tree.test a3 t3.right.left.right = true := by decide +kernel
theorem q3RL : Tree.test a3 t3.right.left = true := Tree.join _ t3.right.left q3RLL q3RLR
theorem q3RRL : Tree.test a3 t3.right.right.left = true := by decide +kernel
theorem q3RRR : Tree.test a3 t3.right.right.right = true := by decide +kernel
theorem q3RR : Tree.test a3 t3.right.right = true := Tree.join _ t3.right.right q3RRL q3RRR
theorem q3R : Tree.test a3 t3.right = true := Tree.join _ t3.right q3RL q3RR
theorem q3 : Tree.test a3 t3 = true := Tree.join _ t3 q3L q3R
def c3 := Tree.read a3 t3
theorem C3 : c3 = phase 16 8 3 := cached _ _ _ q3 A3
def a4 := uncached 16 8 3 v3 c3
theorem A4 : a4 = phase 16 8 4 := phaseNext 16 8 3 _ _ V3 C3
def b4 := fun k => broad 16 8 7 k (memo v3)
theorem B4 : b4 = uniform 16 8 4 := by unfold b4; rw [V3];rfl
end Alias29.Integer.Alias29Check08
end
section
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z4 := fetch data 7
theorem w4 : Tree.test b4 z4 = true := by decide +kernel
def v4 := Tree.read b4 z4
theorem V4 : v4 = uniform 16 8 4 := cached _ _ _ w4 B4
def t4 := fetch data 8
theorem q4LLL : Tree.test a4 t4.left.left.left = true := by decide +kernel
theorem q4LLR : Tree.test a4 t4.left.left.right = true := by decide +kernel
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.join _ t4.left.left q4LLL q4LLR
theorem q4LRL : Tree.test a4 t4.left.right.left = true := by decide +kernel
theorem q4LRR : Tree.test a4 t4.left.right.right = true := by decide +kernel
theorem q4LR : Tree.test a4 t4.left.right = true := Tree.join _ t4.left.right q4LRL q4LRR
theorem q4L : Tree.test a4 t4.left = true := Tree.join _ t4.left q4LL q4LR
theorem q4RLL : Tree.test a4 t4.right.left.left = true := by decide +kernel
theorem q4RLR : Tree.test a4 t4.right.left.right = true := by decide +kernel
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.join _ t4.right.left q4RLL q4RLR
theorem q4RRL : Tree.test a4 t4.right.right.left = true := by decide +kernel
theorem q4RRR : Tree.test a4 t4.right.right.right = true := by decide +kernel
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.join _ t4.right.right q4RRL q4RRR
theorem q4R : Tree.test a4 t4.right = true := Tree.join _ t4.right q4RL q4RR
theorem q4 : Tree.test a4 t4 = true := Tree.join _ t4 q4L q4R
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 8 4 := cached _ _ _ q4 A4
def a5 := uncached 16 8 4 v4 c4
theorem A5 : a5 = phase 16 8 5 := phaseNext 16 8 4 _ _ V4 C4
def b5 := fun k => broad 16 8 6 k (memo v4)
theorem B5 : b5 = uniform 16 8 5 := by unfold b5; rw [V4];rfl
def z5 := fetch data 9
theorem w5 : Tree.test b5 z5 = true := by decide +kernel
def v5 := Tree.read b5 z5
theorem V5 : v5 = uniform 16 8 5 := cached _ _ _ w5 B5
def t5 := fetch data 10
theorem q5LLL : Tree.test a5 t5.left.left.left = true := by decide +kernel
theorem q5LLR : Tree.test a5 t5.left.left.right = true := by decide +kernel
theorem q5LL : Tree.test a5 t5.left.left = true := Tree.join _ t5.left.left q5LLL q5LLR
theorem q5LRL : Tree.test a5 t5.left.right.left = true := by decide +kernel
theorem q5LRR : Tree.test a5 t5.left.right.right = true := by decide +kernel
theorem q5LR : Tree.test a5 t5.left.right = true := Tree.join _ t5.left.right q5LRL q5LRR
theorem q5L : Tree.test a5 t5.left = true := Tree.join _ t5.left q5LL q5LR
theorem q5RLL : Tree.test a5 t5.right.left.left = true := by decide +kernel
theorem q5RLR : Tree.test a5 t5.right.left.right = true := by decide +kernel
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.join _ t5.right.left q5RLL q5RLR
theorem q5RRL : Tree.test a5 t5.right.right.left = true := by decide +kernel
theorem q5RRR : Tree.test a5 t5.right.right.right = true := by decide +kernel
theorem q5RR : Tree.test a5 t5.right.right = true := Tree.join _ t5.right.right q5RRL q5RRR
theorem q5R : Tree.test a5 t5.right = true := Tree.join _ t5.right q5RL q5RR
theorem q5 : Tree.test a5 t5 = true := Tree.join _ t5 q5L q5R
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 8 5 := cached _ _ _ q5 A5
def a6 := uncached 16 8 5 v5 c5
theorem A6 : a6 = phase 16 8 6 := phaseNext 16 8 5 _ _ V5 C5
def b6 := fun k => broad 16 8 5 k (memo v5)
theorem B6 : b6 = uniform 16 8 6 := by unfold b6; rw [V5];rfl
end Alias29.Integer.Alias29Check08
end
section
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z6 := fetch data 11
theorem w6 : Tree.test b6 z6 = true := by decide +kernel
def v6 := Tree.read b6 z6
theorem V6 : v6 = uniform 16 8 6 := cached _ _ _ w6 B6
def t6 := fetch data 12
theorem q6LLL : Tree.test a6 t6.left.left.left = true := by decide +kernel
theorem q6LLR : Tree.test a6 t6.left.left.right = true := by decide +kernel
theorem q6LL : Tree.test a6 t6.left.left = true := Tree.join _ t6.left.left q6LLL q6LLR
theorem q6LRL : Tree.test a6 t6.left.right.left = true := by decide +kernel
theorem q6LRR : Tree.test a6 t6.left.right.right = true := by decide +kernel
theorem q6LR : Tree.test a6 t6.left.right = true := Tree.join _ t6.left.right q6LRL q6LRR
theorem q6L : Tree.test a6 t6.left = true := Tree.join _ t6.left q6LL q6LR
theorem q6RLL : Tree.test a6 t6.right.left.left = true := by decide +kernel
theorem q6RLR : Tree.test a6 t6.right.left.right = true := by decide +kernel
theorem q6RL : Tree.test a6 t6.right.left = true := Tree.join _ t6.right.left q6RLL q6RLR
theorem q6RRL : Tree.test a6 t6.right.right.left = true := by decide +kernel
theorem q6RRR : Tree.test a6 t6.right.right.right = true := by decide +kernel
theorem q6RR : Tree.test a6 t6.right.right = true := Tree.join _ t6.right.right q6RRL q6RRR
theorem q6R : Tree.test a6 t6.right = true := Tree.join _ t6.right q6RL q6RR
theorem q6 : Tree.test a6 t6 = true := Tree.join _ t6 q6L q6R
def c6 := Tree.read a6 t6
theorem C6 : c6 = phase 16 8 6 := cached _ _ _ q6 A6
def a7 := uncached 16 8 6 v6 c6
theorem A7 : a7 = phase 16 8 7 := phaseNext 16 8 6 _ _ V6 C6
def b7 := fun k => broad 16 8 4 k (memo v6)
theorem B7 : b7 = uniform 16 8 7 := by unfold b7; rw [V6];rfl
def z7 := fetch data 13
theorem w7 : Tree.test b7 z7 = true := by decide +kernel
def v7 := Tree.read b7 z7
theorem V7 : v7 = uniform 16 8 7 := cached _ _ _ w7 B7
def t7 := fetch data 14
theorem q7LLL : Tree.test a7 t7.left.left.left = true := by decide +kernel
theorem q7LLR : Tree.test a7 t7.left.left.right = true := by decide +kernel
theorem q7LL : Tree.test a7 t7.left.left = true := Tree.join _ t7.left.left q7LLL q7LLR
theorem q7LRL : Tree.test a7 t7.left.right.left = true := by decide +kernel
theorem q7LRR : Tree.test a7 t7.left.right.right = true := by decide +kernel
theorem q7LR : Tree.test a7 t7.left.right = true := Tree.join _ t7.left.right q7LRL q7LRR
theorem q7L : Tree.test a7 t7.left = true := Tree.join _ t7.left q7LL q7LR
theorem q7RLL : Tree.test a7 t7.right.left.left = true := by decide +kernel
theorem q7RLR : Tree.test a7 t7.right.left.right = true := by decide +kernel
theorem q7RL : Tree.test a7 t7.right.left = true := Tree.join _ t7.right.left q7RLL q7RLR
theorem q7RRL : Tree.test a7 t7.right.right.left = true := by decide +kernel
theorem q7RRR : Tree.test a7 t7.right.right.right = true := by decide +kernel
theorem q7RR : Tree.test a7 t7.right.right = true := Tree.join _ t7.right.right q7RRL q7RRR
theorem q7R : Tree.test a7 t7.right = true := Tree.join _ t7.right q7RL q7RR
theorem q7 : Tree.test a7 t7 = true := Tree.join _ t7 q7L q7R
def c7 := Tree.read a7 t7
theorem C7 : c7 = phase 16 8 7 := cached _ _ _ q7 A7
def a8 := uncached 16 8 7 v7 c7
theorem A8 : a8 = phase 16 8 8 := phaseNext 16 8 7 _ _ V7 C7
def b8 := fun k => broad 16 8 3 k (memo v7)
theorem B8 : b8 = uniform 16 8 8 := by unfold b8; rw [V7];rfl
end Alias29.Integer.Alias29Check08
end
#print axioms Alias29.Integer.Alias29Check08.B8
