import Uniform2754Load14Stage4LLL
import Uniform2754Load14Stage4LLR
import Uniform2754Load14Stage4LRL
import Uniform2754Load14Stage4LRR
import Uniform2754Load14Stage4RLL
import Uniform2754Load14Stage4RLR
import Uniform2754Load14Stage4RRL
import Uniform2754Load14Stage4RRR
noncomputable section
namespace Alias29.Integer.Recover.Load14
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q4LL : Tree.test a4 t4.left.left = true :=
  Tree.join _ t4.left.left q4LLL q4LLR

#print axioms q4LL
theorem q4LR : Tree.test a4 t4.left.right = true :=
  Tree.join _ t4.left.right q4LRL q4LRR

#print axioms q4LR
theorem q4RL : Tree.test a4 t4.right.left = true :=
  Tree.join _ t4.right.left q4RLL q4RLR

#print axioms q4RL
theorem q4RR : Tree.test a4 t4.right.right = true :=
  Tree.join _ t4.right.right q4RRL q4RRR

#print axioms q4RR
theorem q4L : Tree.test a4 t4.left = true :=
  Tree.join _ t4.left q4LL q4LR

#print axioms q4L

theorem q4R : Tree.test a4 t4.right = true :=
  Tree.join _ t4.right q4RL q4RR

#print axioms q4R

theorem q4 : Tree.test a4 t4 = true :=
  Tree.join _ t4 q4L q4R

#print axioms q4

end Alias29.Integer.Recover.Load14
