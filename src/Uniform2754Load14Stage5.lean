import Uniform2754Load14Stage5LLL
import Uniform2754Load14Stage5LLR
import Uniform2754Load14Stage5LRL
import Uniform2754Load14Stage5LRR
import Uniform2754Load14Stage5RLL
import Uniform2754Load14Stage5RLR
import Uniform2754Load14Stage5RRL
import Uniform2754Load14Stage5RRR
noncomputable section
namespace Alias29.Integer.Recover.Load14
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q5LL : Tree.test a5 t5.left.left = true :=
  Tree.join _ t5.left.left q5LLL q5LLR

#print axioms q5LL
theorem q5LR : Tree.test a5 t5.left.right = true :=
  Tree.join _ t5.left.right q5LRL q5LRR

#print axioms q5LR
theorem q5RL : Tree.test a5 t5.right.left = true :=
  Tree.join _ t5.right.left q5RLL q5RLR

#print axioms q5RL
theorem q5RR : Tree.test a5 t5.right.right = true :=
  Tree.join _ t5.right.right q5RRL q5RRR

#print axioms q5RR
theorem q5L : Tree.test a5 t5.left = true :=
  Tree.join _ t5.left q5LL q5LR

#print axioms q5L

theorem q5R : Tree.test a5 t5.right = true :=
  Tree.join _ t5.right q5RL q5RR

#print axioms q5R

theorem q5 : Tree.test a5 t5 = true :=
  Tree.join _ t5 q5L q5R

#print axioms q5

end Alias29.Integer.Recover.Load14
