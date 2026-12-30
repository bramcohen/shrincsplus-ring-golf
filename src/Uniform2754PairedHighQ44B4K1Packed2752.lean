import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B4DataPacked2752
import Uniform2754PairedHighQ44B5DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t1f1 : Mass.checkFast 16 4 Q44B5.output tails 1 1 10 34 = true := by decide +kernel
theorem t1f2 : Mass.checkFast 16 4 Q44B5.output tails 1 2 10 34 = true := by decide +kernel
theorem pair1 : checkPair 16 4 44 10 Q44B5.output output tails 1 = true := by decide +kernel
#print axioms t1f1
#print axioms t1f2
#print axioms pair1
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
