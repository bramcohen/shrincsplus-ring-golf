import Alias29CheckShare
import Alias29Check07C
namespace Alias29.Integer.Alias29Check07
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
theorem V4 : v4 = uniform 16 7 4 := cached _ _ _ w4 B4
theorem q4 : Tree.test a4 t4 = true := checks4.2
theorem q4R : Tree.test a4 t4.right = true := Tree.passR q4
theorem q4RR : Tree.test a4 t4.right.right = true := Tree.passR q4R
theorem q4RL : Tree.test a4 t4.right.left = true := Tree.passL q4R
theorem q4L : Tree.test a4 t4.left = true := Tree.passL q4
theorem q4LR : Tree.test a4 t4.left.right = true := Tree.passR q4L
theorem q4LL : Tree.test a4 t4.left.left = true := Tree.passL q4L
def c4 := Tree.read a4 t4
theorem C4 : c4 = phase 16 7 4 := cached _ _ _ q4 A4
def a5 := uncached 16 7 4 v4 c4
theorem A5 : a5 = phase 16 7 5 := phaseNext 16 7 4 _ _ V4 C4
def b5 := fun k => broad 16 7 6 k (memo v4)
theorem B5 : b5 = uniform 16 7 5 := by unfold b5; rw [V4];rfl
def z5 := fetch data 9
def t5 := fetch data 10
theorem checks5 : Tree.test b5 z5 = true ∧ Tree.test a5 t5 = true :=
  Tree.stage (by decide +kernel)
theorem w5 : Tree.test b5 z5 = true := checks5.1
def v5 := Tree.read b5 z5
theorem V5 : v5 = uniform 16 7 5 := cached _ _ _ w5 B5
theorem q5 : Tree.test a5 t5 = true := checks5.2
theorem q5R : Tree.test a5 t5.right = true := Tree.passR q5
theorem q5RR : Tree.test a5 t5.right.right = true := Tree.passR q5R
theorem q5RL : Tree.test a5 t5.right.left = true := Tree.passL q5R
theorem q5L : Tree.test a5 t5.left = true := Tree.passL q5
theorem q5LR : Tree.test a5 t5.left.right = true := Tree.passR q5L
theorem q5LL : Tree.test a5 t5.left.left = true := Tree.passL q5L
def c5 := Tree.read a5 t5
theorem C5 : c5 = phase 16 7 5 := cached _ _ _ q5 A5
def a6 := uncached 16 7 5 v5 c5
theorem A6 : a6 = phase 16 7 6 := phaseNext 16 7 5 _ _ V5 C5
def b6 := fun k => broad 16 7 5 k (memo v5)
theorem B6 : b6 = uniform 16 7 6 := by unfold b6; rw [V5];rfl
#print axioms checks4
#print axioms w4
#print axioms q4
#print axioms q4R
#print axioms q4RR
#print axioms q4RL
#print axioms q4L
#print axioms q4LR
#print axioms q4LL
#print axioms checks5
#print axioms w5
#print axioms q5
#print axioms q5R
#print axioms q5RR
#print axioms q5RL
#print axioms q5L
#print axioms q5LR
#print axioms q5LL
end Alias29.Integer.Alias29Check07
