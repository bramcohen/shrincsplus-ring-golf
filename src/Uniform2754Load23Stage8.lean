import Uniform2754Load23Stage8LLL
import Uniform2754Load23Stage8LLR
import Uniform2754Load23Stage8LRL
import Uniform2754Load23Stage8LRR
import Uniform2754Load23Stage8RLL
import Uniform2754Load23Stage8RLR
import Uniform2754Load23Stage8RRL
import Uniform2754Load23Stage8RRR
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q8LL : Tree.test a8 t8.left.left = true :=
  Tree.join _ t8.left.left q8LLL q8LLR

#print axioms q8LL
theorem q8LR : Tree.test a8 t8.left.right = true :=
  Tree.join _ t8.left.right q8LRL q8LRR

#print axioms q8LR
theorem q8RL : Tree.test a8 t8.right.left = true :=
  Tree.join _ t8.right.left q8RLL q8RLR

#print axioms q8RL
theorem q8RR : Tree.test a8 t8.right.right = true :=
  Tree.join _ t8.right.right q8RRL q8RRR

#print axioms q8RR
theorem q8L : Tree.test a8 t8.left = true :=
  Tree.join _ t8.left q8LL q8LR

#print axioms q8L

theorem q8R : Tree.test a8 t8.right = true :=
  Tree.join _ t8.right q8RL q8RR

#print axioms q8R

theorem q8 : Tree.test a8 t8 = true :=
  Tree.join _ t8 q8L q8R

#print axioms q8

end Alias29.Integer.Recover.Load23
