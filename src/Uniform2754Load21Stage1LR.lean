import Uniform2754Load21Stage1LRL
import Uniform2754Load21Stage1LRR
noncomputable section
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LR : Tree.test a1 t1.left.right = true :=
  Tree.join _ t1.left.right q1LRL q1LRR

#print axioms q1LR

end Alias29.Integer.Recover.Load21
