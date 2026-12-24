import Uniform2754Load16Stage6LL
import Uniform2754Load16Stage6LR
import Uniform2754Load16Stage6RL
import Uniform2754Load16Stage6RR
noncomputable section
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q6L : Tree.test a6 t6.left = true := Tree.join _ t6.left q6LL q6LR
theorem q6R : Tree.test a6 t6.right = true := Tree.join _ t6.right q6RL q6RR
theorem q6 : Tree.test a6 t6 = true := Tree.join _ t6 q6L q6R

end Alias29.Integer.Recover.Load16
