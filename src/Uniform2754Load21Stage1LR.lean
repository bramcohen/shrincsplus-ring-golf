import Uniform2754Load21Stage1LRL
import Uniform2754Load21Stage1LRR
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q1LR : Tree.test a1 t1.left.right = true := Tree.join _ t1.left.right q1LRL q1LRR
end Alias29.Integer.Recover.Load21
