import Uniform2754Load22Stage2RRL
import Uniform2754Load22Stage2RRR
noncomputable section
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2RR : Tree.test a2 t2.right.right = true :=
  Tree.join _ t2.right.right q2RRL q2RRR

#print axioms q2RR

end Alias29.Integer.Recover.Load22
