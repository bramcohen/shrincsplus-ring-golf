import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B5DataPacked2752
import Uniform2754PairedHighQ34B6DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t2f1 : Mass.checkFast 16 5 Q34B6.output tails 2 1 8 25 = true := by decide +kernel
theorem t2f2 : Mass.checkFast 16 5 Q34B6.output tails 2 2 8 25 = true := by decide +kernel
theorem pair2 : checkPair 16 5 34 8 Q34B6.output output tails 2 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
