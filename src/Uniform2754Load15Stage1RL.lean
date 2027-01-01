import Uniform2754Load15Stage1RLL
import Uniform2754Load15Stage1RLR
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1RL : Tree.test a1 t1.right.left = true :=
  Tree.join _ t1.right.left q1RLL q1RLR

#print axioms q1RL

end Alias29.Integer.Recover.Load15
