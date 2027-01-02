import Uniform2754Load17Stage8LLL
import Uniform2754Load17Stage8LLR
import Uniform2754Load17Stage8LRL
import Uniform2754Load17Stage8LRR
import Uniform2754Load17Stage8RLL
import Uniform2754Load17Stage8RLR
import Uniform2754Load17Stage8RRL
import Uniform2754Load17Stage8RRR
namespace Alias29.Integer.Recover.Load17
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q8 : Tree.test a8 t8 = true := Tree.join _ t8 (Tree.join _ t8.left q8LL q8LR) (Tree.join _ t8.right q8RL q8RR)
end Alias29.Integer.Recover.Load17
