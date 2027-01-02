import Uniform2754Load15Stage4LLL
import Uniform2754Load15Stage4LLR
import Uniform2754Load15Stage4LRL
import Uniform2754Load15Stage4LRR
import Uniform2754Load15Stage4RLL
import Uniform2754Load15Stage4RLR
import Uniform2754Load15Stage4RRL
import Uniform2754Load15Stage4RRR
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q4 : Tree.test a4 t4 = true := Tree.join _ t4 (Tree.join _ t4.left q4LL q4LR) (Tree.join _ t4.right q4RL q4RR)
end Alias29.Integer.Recover.Load15
