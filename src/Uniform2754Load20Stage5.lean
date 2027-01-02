import Uniform2754Load20Stage5LLL
import Uniform2754Load20Stage5LLR
import Uniform2754Load20Stage5LRL
import Uniform2754Load20Stage5LRR
import Uniform2754Load20Stage5RLL
import Uniform2754Load20Stage5RLR
import Uniform2754Load20Stage5RRL
import Uniform2754Load20Stage5RRR
namespace Alias29.Integer.Recover.Load20
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
theorem q5 : Tree.test a5 t5 = true := Tree.join _ t5 (Tree.join _ t5.left q5LL q5LR) (Tree.join _ t5.right q5RL q5RR)
end Alias29.Integer.Recover.Load20
