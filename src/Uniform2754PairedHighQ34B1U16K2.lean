import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B1U16Data
import Uniform2754PairedHighQ34B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t2f1 : Mass.checkFast 16 1 Q34B2.output tails 2 1 8 25 = true := by decide +kernel
theorem t2f2 : Mass.checkFast 16 1 Q34B2.output tails 2 2 8 25 = true := by decide +kernel
theorem pair2 : checkPair 16 1 34 8 Q34B2.output output tails 2 = true := by decide +kernel
#print axioms pair2
#print axioms t2f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
