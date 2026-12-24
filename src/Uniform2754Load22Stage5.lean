import Uniform2754Load22Stage5LL
import Uniform2754Load22Stage5LR
import Uniform2754Load22Stage5RL
import Uniform2754Load22Stage5RR
noncomputable section
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q5L : Tree.test a5 t5.left = true := Tree.join _ t5.left q5LL q5LR
theorem q5R : Tree.test a5 t5.right = true := Tree.join _ t5.right q5RL q5RR
theorem q5 : Tree.test a5 t5 = true := Tree.join _ t5 q5L q5R

end Alias29.Integer.Recover.Load22
