import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B1U32DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t5f1 : Mass.checkFast 32 1 Q34B2.output tails 5 1 8 22 = true := by decide +kernel
theorem t5f2 : Mass.checkFast 32 1 Q34B2.output tails 5 2 8 22 = true := by decide +kernel
theorem pair5 : checkPair 32 1 34 8 Q34B2.output output tails 5 = true := by decide +kernel
#print axioms t5f1
#print axioms t5f2
#print axioms pair5
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U32
