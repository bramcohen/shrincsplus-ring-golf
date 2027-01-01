import Uniform2754Load18Stage6LLL
import Uniform2754Load18Stage6LLR
import Uniform2754Load18Stage6LRL
import Uniform2754Load18Stage6LRR
import Uniform2754Load18Stage6RLL
import Uniform2754Load18Stage6RLR
import Uniform2754Load18Stage6RRL
import Uniform2754Load18Stage6RRR
noncomputable section
namespace Alias29.Integer.Recover.Load18
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q6LL : Tree.test a6 t6.left.left = true :=
  Tree.join _ t6.left.left q6LLL q6LLR

#print axioms q6LL

theorem q6LR : Tree.test a6 t6.left.right = true :=
  Tree.join _ t6.left.right q6LRL q6LRR

#print axioms q6LR

theorem q6RL : Tree.test a6 t6.right.left = true :=
  Tree.join _ t6.right.left q6RLL q6RLR

#print axioms q6RL

theorem q6RR : Tree.test a6 t6.right.right = true :=
  Tree.join _ t6.right.right q6RRL q6RRR

#print axioms q6RR

theorem q6 : Tree.test a6 t6 = true :=
  Tree.join _ t6 (Tree.join _ t6.left q6LL q6LR) (Tree.join _ t6.right q6RL q6RR)

#print axioms q6

end Alias29.Integer.Recover.Load18
