import Uniform2754Load19Stage4LL
import Uniform2754Load19Stage4LR
import Uniform2754Load19Stage4RL
import Uniform2754Load19Stage4RR
noncomputable section
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q4L : Tree.test a4 t4.left = true := Tree.join _ t4.left q4LL q4LR
theorem q4R : Tree.test a4 t4.right = true := Tree.join _ t4.right q4RL q4RR
theorem q4 : Tree.test a4 t4 = true := Tree.join _ t4 q4L q4R

end Alias29.Integer.Recover.Load19
