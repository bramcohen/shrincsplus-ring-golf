import Uniform2754Load20Stage2LL
import Uniform2754Load20Stage2LR
import Uniform2754Load20Stage2RL
import Uniform2754Load20Stage2RR
noncomputable section
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false
theorem q2L : Tree.test a2 t2.left = true := Tree.join _ t2.left q2LL q2LR
theorem q2R : Tree.test a2 t2.right = true := Tree.join _ t2.right q2RL q2RR
theorem q2 : Tree.test a2 t2 = true := Tree.join _ t2 q2L q2R

end Alias29.Integer.Recover.Load20
