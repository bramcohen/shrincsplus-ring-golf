import Uniform2754Load15Stage3LLL
import Uniform2754Load15Stage3LLR
import Uniform2754Load15Stage3LRL
import Uniform2754Load15Stage3LRR
import Uniform2754Load15Stage3RLL
import Uniform2754Load15Stage3RLR
import Uniform2754Load15Stage3RRL
import Uniform2754Load15Stage3RRR
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q3 : Tree.test a3 t3 = true := Tree.join _ t3 (Tree.join _ t3.left q3LL q3LR) (Tree.join _ t3.right q3RL q3RR)
end Alias29.Integer.Recover.Load15
