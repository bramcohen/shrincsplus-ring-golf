import Uniform2754ChainCompactStore3
import Uniform2754ChainCompactStore9
import Uniform2754ChainCompactStore3Words2752
import Uniform2754ChainCompactStore9Words2752

namespace Uniform2754.ChainCompact.Page.Dataset
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem tags3_agree : WordsB3.tags = B3.tags := rfl
#print axioms tags3_agree
theorem protos3_agree : WordsB3.protos = B3.protos := rfl
#print axioms protos3_agree
theorem tags9_agree : WordsB9.tags = B9.tags := rfl
#print axioms tags9_agree
theorem protos9_agree : WordsB9.protos = B9.protos := rfl
#print axioms protos9_agree

end Uniform2754.ChainCompact.Page.Dataset
