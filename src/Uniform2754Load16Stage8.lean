import Uniform2754Load16Stage8LLL
import Uniform2754Load16Stage8LLR
import Uniform2754Load16Stage8LRL
import Uniform2754Load16Stage8LRR
import Uniform2754Load16Stage8RLL
import Uniform2754Load16Stage8RLR
import Uniform2754Load16Stage8RRL
import Uniform2754Load16Stage8RRR
namespace Alias29.Integer.Recover.Load16
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q8 : Tree.test a8 t8 = true := Tree.join8p _ _ q8LLL q8LLR q8LRL q8LRR q8RLL q8RLR q8RRL q8RRR
end Alias29.Integer.Recover.Load16
