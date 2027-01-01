import Uniform2754Load15Stage1LLL
import Uniform2754Load15Stage1LLR
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1LL : Tree.test a1 t1.left.left = true :=
  Tree.join _ t1.left.left q1LLL q1LLR

#print axioms q1LL

end Alias29.Integer.Recover.Load15
