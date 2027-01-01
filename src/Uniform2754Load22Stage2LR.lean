import Uniform2754Load22Stage2LRL
import Uniform2754Load22Stage2LRR
noncomputable section
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2LR : Tree.test a2 t2.left.right = true :=
  Tree.join _ t2.left.right q2LRL q2LRR

#print axioms q2LR

end Alias29.Integer.Recover.Load22
