import Uniform2754Load22Stage2RLL
import Uniform2754Load22Stage2RLR
noncomputable section
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2RL : Tree.test a2 t2.right.left = true :=
  Tree.join _ t2.right.left q2RLL q2RLR

#print axioms q2RL

end Alias29.Integer.Recover.Load22
