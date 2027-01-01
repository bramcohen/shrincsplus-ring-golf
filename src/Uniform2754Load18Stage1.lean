import Uniform2754Load18Stage1LLL
import Uniform2754Load18Stage1LLR
import Uniform2754Load18Stage1LRL
import Uniform2754Load18Stage1LRR
import Uniform2754Load18Stage1RLL
import Uniform2754Load18Stage1RLR
import Uniform2754Load18Stage1RRL
import Uniform2754Load18Stage1RRR
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LL : Tree.test a1 t1.left.left = true :=
  Tree.join _ t1.left.left q1LLL q1LLR

#print axioms q1LL

theorem q1LR : Tree.test a1 t1.left.right = true :=
  Tree.join _ t1.left.right q1LRL q1LRR

#print axioms q1LR

theorem q1RL : Tree.test a1 t1.right.left = true :=
  Tree.join _ t1.right.left q1RLL q1RLR

#print axioms q1RL

theorem q1RR : Tree.test a1 t1.right.right = true :=
  Tree.join _ t1.right.right q1RRL q1RRR

#print axioms q1RR

theorem q1 : Tree.test a1 t1 = true :=
  Tree.join _ t1 (Tree.join _ t1.left q1LL q1LR) (Tree.join _ t1.right q1RL q1RR)

#print axioms q1

end Alias29.Integer.Recover.Load18
