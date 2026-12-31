import Alias29CheckShare
import Alias29Check08E
namespace Alias29.Integer.Alias29Check08
set_option maxRecDepth 65000
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
def z8 := fetch data 15
def t8 := fetch data 16
theorem checks8 : Tree.test b8 z8 = true ∧ Tree.test a8 t8 = true :=
  Tree.stage (by decide +kernel)
theorem w8 : Tree.test b8 z8 = true := checks8.1
def v8 := Tree.read b8 z8
theorem V8 : v8 = uniform 16 8 8 := cached _ _ _ w8 B8
theorem q8 : Tree.test a8 t8 = true := checks8.2
theorem q8R : Tree.test a8 t8.right = true := Tree.passR q8
theorem q8RR : Tree.test a8 t8.right.right = true := Tree.passR q8R
theorem q8RRR : Tree.test a8 t8.right.right.right = true := Tree.passR q8RR
theorem q8RRL : Tree.test a8 t8.right.right.left = true := Tree.passL q8RR
theorem q8RL : Tree.test a8 t8.right.left = true := Tree.passL q8R
theorem q8RLR : Tree.test a8 t8.right.left.right = true := Tree.passR q8RL
theorem q8RLL : Tree.test a8 t8.right.left.left = true := Tree.passL q8RL
theorem q8L : Tree.test a8 t8.left = true := Tree.passL q8
theorem q8LR : Tree.test a8 t8.left.right = true := Tree.passR q8L
theorem q8LRR : Tree.test a8 t8.left.right.right = true := Tree.passR q8LR
theorem q8LRL : Tree.test a8 t8.left.right.left = true := Tree.passL q8LR
theorem q8LL : Tree.test a8 t8.left.left = true := Tree.passL q8L
theorem q8LLR : Tree.test a8 t8.left.left.right = true := Tree.passR q8LL
theorem q8LLL : Tree.test a8 t8.left.left.left = true := Tree.passL q8LL
def c8 := Tree.read a8 t8
theorem C8 : c8 = phase 16 8 8 := cached _ _ _ q8 A8
def a9 := uncached 16 8 8 v8 c8
theorem A9 : a9 = phase 16 8 9 := phaseNext 16 8 8 _ _ V8 C8
def b9 := fun k => broad 16 8 2 k (memo v8)
theorem B9 : b9 = uniform 16 8 9 := by unfold b9; rw [V8];rfl
def z9 := fetch data 17
def t9 := fetch data 18
theorem checks9 : Tree.test b9 z9 = true ∧ Tree.test a9 t9 = true :=
  Tree.stage (by decide +kernel)
theorem w9 : Tree.test b9 z9 = true := checks9.1
def v9 := Tree.read b9 z9
theorem V9 : v9 = uniform 16 8 9 := cached _ _ _ w9 B9
theorem q9 : Tree.test a9 t9 = true := checks9.2
theorem q9R : Tree.test a9 t9.right = true := Tree.passR q9
theorem q9L : Tree.test a9 t9.left = true := Tree.passL q9
def c9 := Tree.read a9 t9
theorem C9 : c9 = phase 16 8 9 := cached _ _ _ q9 A9
#print axioms checks8
#print axioms w8
#print axioms q8
#print axioms q8R
#print axioms q8RR
#print axioms q8RRR
#print axioms q8RRL
#print axioms q8RL
#print axioms q8RLR
#print axioms q8RLL
#print axioms q8L
#print axioms q8LR
#print axioms q8LRR
#print axioms q8LRL
#print axioms q8LL
#print axioms q8LLR
#print axioms q8LLL
#print axioms checks9
#print axioms w9
#print axioms q9
#print axioms q9R
#print axioms q9L
end Alias29.Integer.Alias29Check08
