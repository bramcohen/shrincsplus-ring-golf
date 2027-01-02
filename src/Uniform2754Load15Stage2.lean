import Uniform2754Load15Stage2LLL
import Uniform2754Load15Stage2LLR
import Uniform2754Load15Stage2LRL
import Uniform2754Load15Stage2LRR
import Uniform2754Load15Stage2RLL
import Uniform2754Load15Stage2RLR
import Uniform2754Load15Stage2RRL
import Uniform2754Load15Stage2RRR
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q2 : Tree.test a2 t2 = true := Tree.join _ t2 (Tree.join _ t2.left q2LL q2LR) (Tree.join _ t2.right q2RL q2RR)
end Alias29.Integer.Recover.Load15
