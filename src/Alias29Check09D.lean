import Alias29CheckShare
import Alias29Check09C
namespace Alias29.Integer.Alias29Check09
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z4 := fetch data 7
def t4 := fetch data 8
theorem checks4 : Tree.test b4 z4 = true ∧ Tree.test a4 t4 = true :=
  Tree.stage (by decide +kernel)
theorem w4 : Tree.test b4 z4 = true := checks4.1
def v4 := Tree.read b4 z4
theorem V4 : v4 = uniform 16 9 4 := cached _ _ _ w4 B4
theorem q4 : Tree.test a4 t4 = true := checks4.2
theorem q4R : Tree.test a4 t4.right = true := Tree.passR q4
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.passR q4R
theorem q4RRR : Tree.test a4 t4.right.right.right = true := Tree.passR q4RR
theorem q4RRL : Tree.test a4 t4.right.right.left = true := Tree.passL q4RR
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.passL q4R
theorem q4RLR : Tree.test a4 t4.right.left.right = true := Tree.passR q4RL
theorem q4RLL : Tree.test a4 t4.right.left.left = true := Tree.passL q4RL
theorem q4L : Tree.test a4 t4.left = true := Tree.passL q4
theorem q4LR : Tree.test a4 t4.left.right = true := Tree.passR q4L
theorem q4LRR : Tree.test a4 t4.left.right.right = true := Tree.passR q4LR
theorem q4LRL : Tree.test a4 t4.left.right.left = true := Tree.passL q4LR
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.passL q4L
theorem q4LLR : Tree.test a4 t4.left.left.right = true := Tree.passR q4LL
theorem q4LLL : Tree.test a4 t4.left.left.left = true := Tree.passL q4LL
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 9 4 := cached _ _ _ q4 A4
def a5 := uncached 16 9 4 v4 c4
theorem A5 : a5 = phase 16 9 5 := phaseNext 16 9 4 _ _ V4 C4
def b5 := fun k => broad 16 9 6 k (memo v4)
theorem B5 : b5 = uniform 16 9 5 := by unfold b5; rw [V4];rfl
def z5 := fetch data 9
def t5 := fetch data 10
theorem checks5 : Tree.test b5 z5 = true ∧ Tree.test a5 t5 = true :=
  Tree.stage (by decide +kernel)
theorem w5 : Tree.test b5 z5 = true := checks5.1
def v5 := Tree.read b5 z5
theorem V5 : v5 = uniform 16 9 5 := cached _ _ _ w5 B5
theorem q5 : Tree.test a5 t5 = true := checks5.2
theorem q5R : Tree.test a5 t5.right = true := Tree.passR q5
theorem q5RR : Tree.test a5 t5.right.right = true := Tree.passR q5R
theorem q5RRR : Tree.test a5 t5.right.right.right = true := Tree.passR q5RR
theorem q5RRL : Tree.test a5 t5.right.right.left = true := Tree.passL q5RR
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.passL q5R
theorem q5RLR : Tree.test a5 t5.right.left.right = true := Tree.passR q5RL
theorem q5RLL : Tree.test a5 t5.right.left.left = true := Tree.passL q5RL
theorem q5L : Tree.test a5 t5.left = true := Tree.passL q5
theorem q5LR : Tree.test a5 t5.left.right = true := Tree.passR q5L
theorem q5LRR : Tree.test a5 t5.left.right.right = true := Tree.passR q5LR
theorem q5LRL : Tree.test a5 t5.left.right.left = true := Tree.passL q5LR
theorem q5LL : Tree.test a5 t5.left.left = true := Tree.passL q5L
theorem q5LLR : Tree.test a5 t5.left.left.right = true := Tree.passR q5LL
theorem q5LLL : Tree.test a5 t5.left.left.left = true := Tree.passL q5LL
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 9 5 := cached _ _ _ q5 A5
def a6 := uncached 16 9 5 v5 c5
theorem A6 : a6 = phase 16 9 6 := phaseNext 16 9 5 _ _ V5 C5
def b6 := fun k => broad 16 9 5 k (memo v5)
theorem B6 : b6 = uniform 16 9 6 := by unfold b6; rw [V5];rfl
#print axioms checks4
#print axioms w4
#print axioms q4
#print axioms q4R
#print axioms q4RR
#print axioms q4RRR
#print axioms q4RRL
#print axioms q4RL
#print axioms q4RLR
#print axioms q4RLL
#print axioms q4L
#print axioms q4LR
#print axioms q4LRR
#print axioms q4LRL
#print axioms q4LL
#print axioms q4LLR
#print axioms q4LLL
#print axioms checks5
#print axioms w5
#print axioms q5
#print axioms q5R
#print axioms q5RR
#print axioms q5RRR
#print axioms q5RRL
#print axioms q5RL
#print axioms q5RLR
#print axioms q5RLL
#print axioms q5L
#print axioms q5LR
#print axioms q5LRR
#print axioms q5LRL
#print axioms q5LL
#print axioms q5LLR
#print axioms q5LLL
end Alias29.Integer.Alias29Check09
