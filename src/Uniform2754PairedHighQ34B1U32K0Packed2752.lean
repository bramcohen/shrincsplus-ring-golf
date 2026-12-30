import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B1U32DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t0f1 : Mass.checkFast 32 1 Q34B2.output tails 0 1 8 27 = true := by decide +kernel
theorem t0f2 : Mass.checkFast 32 1 Q34B2.output tails 0 2 8 27 = true := by decide +kernel
theorem pair0 : checkPair 32 1 34 8 Q34B2.output output tails 0 = true := by decide +kernel
#print axioms t0f1
#print axioms t0f2
#print axioms pair0
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
