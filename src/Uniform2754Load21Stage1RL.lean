import Uniform2754Load21Stage1RLL
import Uniform2754Load21Stage1RLR
namespace Alias29.Integer.Recover.Load21
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q1RL : Tree.test a1 t1.right.left = true := Tree.join _ t1.right.left q1RLL q1RLR
end Alias29.Integer.Recover.Load21
