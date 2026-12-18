import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B6Data
import Uniform2754PairedHighQ34B7Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B6
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t4f1 : Mass.checkFast 16 6 Q34B7.output tails 4 1 8 23 = true := by decide +kernel
theorem t4f2 : Mass.checkFast 16 6 Q34B7.output tails 4 2 8 23 = true := by decide +kernel
theorem pair4 : checkPair 16 6 34 8 Q34B7.output output tails 4 = true := by decide +kernel
#print axioms pair4
#print axioms t4f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B6
