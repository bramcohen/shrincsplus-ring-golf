import Uniform2754Load22Stage7LLL
import Uniform2754Load22Stage7LLR
import Uniform2754Load22Stage7LRL
import Uniform2754Load22Stage7LRR
import Uniform2754Load22Stage7RLL
import Uniform2754Load22Stage7RLR
import Uniform2754Load22Stage7RRL
import Uniform2754Load22Stage7RRR
noncomputable section
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q7LL : Tree.test a7 t7.left.left = true :=
  Tree.join _ t7.left.left q7LLL q7LLR

#print axioms q7LL
theorem q7LR : Tree.test a7 t7.left.right = true :=
  Tree.join _ t7.left.right q7LRL q7LRR

#print axioms q7LR
theorem q7RL : Tree.test a7 t7.right.left = true :=
  Tree.join _ t7.right.left q7RLL q7RLR

#print axioms q7RL
theorem q7RR : Tree.test a7 t7.right.right = true :=
  Tree.join _ t7.right.right q7RRL q7RRR

#print axioms q7RR
theorem q7L : Tree.test a7 t7.left = true :=
  Tree.join _ t7.left q7LL q7LR

#print axioms q7L

theorem q7R : Tree.test a7 t7.right = true :=
  Tree.join _ t7.right q7RL q7RR

#print axioms q7R

theorem q7 : Tree.test a7 t7 = true :=
  Tree.join _ t7 q7L q7R

#print axioms q7

end Alias29.Integer.Recover.Load22
