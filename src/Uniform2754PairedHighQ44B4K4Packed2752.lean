import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B4DataPacked2752
import Uniform2754PairedHighQ44B5DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t4f1 : Mass.checkFast 16 4 Q44B5.output tails 4 1 10 31 = true := by decide +kernel
theorem t4f2 : Mass.checkFast 16 4 Q44B5.output tails 4 2 10 31 = true := by decide +kernel
theorem pair4 : checkPair 16 4 44 10 Q44B5.output output tails 4 = true := by decide +kernel
#print axioms t4f1
#print axioms t4f2
#print axioms pair4
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
