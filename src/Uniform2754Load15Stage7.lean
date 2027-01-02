import Uniform2754Load15Stage7LLL
import Uniform2754Load15Stage7LLR
import Uniform2754Load15Stage7LRL
import Uniform2754Load15Stage7LRR
import Uniform2754Load15Stage7RLL
import Uniform2754Load15Stage7RLR
import Uniform2754Load15Stage7RRL
import Uniform2754Load15Stage7RRR
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q7 : Tree.test a7 t7 = true := Tree.join _ t7 (Tree.join _ t7.left q7LL q7LR) (Tree.join _ t7.right q7RL q7RR)
end Alias29.Integer.Recover.Load15
