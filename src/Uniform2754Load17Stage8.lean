import Uniform2754Load17Stage8LL
import Uniform2754Load17Stage8LR
import Uniform2754Load17Stage8RL
import Uniform2754Load17Stage8RR
noncomputable section
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q8L : Tree.test a8 t8.left = true := Tree.join _ t8.left q8LL q8LR
theorem q8R : Tree.test a8 t8.right = true := Tree.join _ t8.right q8RL q8RR
theorem q8 : Tree.test a8 t8 = true := Tree.join _ t8 q8L q8R

end Alias29.Integer.Recover.Load17
