import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B4DataPacked2752
import Uniform2754PairedHighQ34B5DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t4f1 : Mass.checkFast 16 4 Q34B5.output tails 4 1 8 23 = true := by decide +kernel
theorem t4f2 : Mass.checkFast 16 4 Q34B5.output tails 4 2 8 23 = true := by decide +kernel
theorem pair4 : checkPair 16 4 34 8 Q34B5.output output tails 4 = true := by decide +kernel
#print axioms t4f1
#print axioms t4f2
#print axioms pair4
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
