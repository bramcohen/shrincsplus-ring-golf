import Uniform2754Load14Stage3LLL
import Uniform2754Load14Stage3LLR
import Uniform2754Load14Stage3LRL
import Uniform2754Load14Stage3LRR
import Uniform2754Load14Stage3RLL
import Uniform2754Load14Stage3RLR
import Uniform2754Load14Stage3RRL
import Uniform2754Load14Stage3RRR
noncomputable section
namespace Alias29.Integer.Recover.Load14
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q3LL : Tree.test a3 t3.left.left = true :=
  Tree.join _ t3.left.left q3LLL q3LLR

#print axioms q3LL
theorem q3LR : Tree.test a3 t3.left.right = true :=
  Tree.join _ t3.left.right q3LRL q3LRR

#print axioms q3LR
theorem q3RL : Tree.test a3 t3.right.left = true :=
  Tree.join _ t3.right.left q3RLL q3RLR

#print axioms q3RL
theorem q3RR : Tree.test a3 t3.right.right = true :=
  Tree.join _ t3.right.right q3RRL q3RRR

#print axioms q3RR
theorem q3L : Tree.test a3 t3.left = true :=
  Tree.join _ t3.left q3LL q3LR

#print axioms q3L

theorem q3R : Tree.test a3 t3.right = true :=
  Tree.join _ t3.right q3RL q3RR

#print axioms q3R

theorem q3 : Tree.test a3 t3 = true :=
  Tree.join _ t3 q3L q3R

#print axioms q3

end Alias29.Integer.Recover.Load14
