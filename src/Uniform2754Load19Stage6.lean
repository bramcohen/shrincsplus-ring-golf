import Uniform2754Load19Stage6LLL
import Uniform2754Load19Stage6LLR
import Uniform2754Load19Stage6LRL
import Uniform2754Load19Stage6LRR
import Uniform2754Load19Stage6RLL
import Uniform2754Load19Stage6RLR
import Uniform2754Load19Stage6RRL
import Uniform2754Load19Stage6RRR
namespace Alias29.Integer.Recover.Load19
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q6 : Tree.test a6 t6 = true := Tree.join _ t6 (Tree.join _ t6.left q6LL q6LR) (Tree.join _ t6.right q6RL q6RR)
end Alias29.Integer.Recover.Load19
