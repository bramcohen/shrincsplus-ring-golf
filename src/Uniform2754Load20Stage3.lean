import Uniform2754Load20Stage3LL
import Uniform2754Load20Stage3LR
import Uniform2754Load20Stage3RL
import Uniform2754Load20Stage3RR
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q3L : Tree.test a3 t3.left = true := Tree.join _ t3.left q3LL q3LR
theorem q3R : Tree.test a3 t3.right = true := Tree.join _ t3.right q3RL q3RR
theorem q3 : Tree.test a3 t3 = true := Tree.join _ t3 q3L q3R

end Alias29.Integer.Recover.Load20
