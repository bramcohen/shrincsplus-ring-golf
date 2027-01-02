import Uniform2754Load22Stage2LL
import Uniform2754Load22Stage2LR
import Uniform2754Load22Stage2RL
import Uniform2754Load22Stage2RR
namespace Alias29.Integer.Recover.Load22
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q2 : Tree.test a2 t2 = true := Tree.join4 _ _ q2LL q2LR q2RL q2RR
end Alias29.Integer.Recover.Load22
