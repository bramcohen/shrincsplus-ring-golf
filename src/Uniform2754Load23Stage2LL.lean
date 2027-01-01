import Uniform2754Load23Stage2LLL
import Uniform2754Load23Stage2LLR
noncomputable section
namespace Alias29.Integer.Recover.Load23
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2LL : Tree.test a2 t2.left.left = true :=
  Tree.join _ t2.left.left q2LLL q2LLR

#print axioms q2LL

end Alias29.Integer.Recover.Load23
