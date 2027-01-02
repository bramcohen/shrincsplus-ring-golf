import Uniform2754Load17Stage1LLL
import Uniform2754Load17Stage1LLR
import Uniform2754Load17Stage1LRL
import Uniform2754Load17Stage1LRR
import Uniform2754Load17Stage1RLL
import Uniform2754Load17Stage1RLR
import Uniform2754Load17Stage1RRL
import Uniform2754Load17Stage1RRR
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q1 : Tree.test a1 t1 = true := Tree.join _ t1 (Tree.join _ t1.left q1LL q1LR) (Tree.join _ t1.right q1RL q1RR)
end Alias29.Integer.Recover.Load17
