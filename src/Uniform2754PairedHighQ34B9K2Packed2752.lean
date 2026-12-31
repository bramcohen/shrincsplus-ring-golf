import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B9DataPacked2752
import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t2f1 : Mass.checkFast 16 9 Q34B10.output tails 2 1 8 25 = true := by decide +kernel
theorem t2f2 : Mass.checkFast 16 9 Q34B10.output tails 2 2 8 25 = true := by decide +kernel
theorem pair2 : checkPair 16 9 34 8 Q34B10.output output tails 2 = true := by decide +kernel
#print axioms t2f1
#print axioms t2f2
#print axioms pair2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
