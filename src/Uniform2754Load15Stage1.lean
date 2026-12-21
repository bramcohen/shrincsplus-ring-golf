import Uniform2754Load15Stage1LL
import Uniform2754Load15Stage1LR
import Uniform2754Load15Stage1RL
import Uniform2754Load15Stage1RR
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q1L : Tree.test a1 t1.left = true := Tree.join _ t1.left q1LL q1LR
theorem q1R : Tree.test a1 t1.right = true := Tree.join _ t1.right q1RL q1RR
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 q1L q1R

end Alias29.Integer.Recover.Load15
