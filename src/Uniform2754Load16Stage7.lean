import Uniform2754Load16Stage7LL
import Uniform2754Load16Stage7LR
import Uniform2754Load16Stage7RL
import Uniform2754Load16Stage7RR
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q7L : Tree.test a7 t7.left = true := Tree.join _ t7.left q7LL q7LR
theorem q7R : Tree.test a7 t7.right = true := Tree.join _ t7.right q7RL q7RR
theorem q7 : Tree.test a7 t7 = true := Tree.join _ t7 q7L q7R

end Alias29.Integer.Recover.Load16
