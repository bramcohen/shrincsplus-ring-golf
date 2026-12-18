import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B5Data
import Uniform2754PairedHighQ44B6Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B5
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t5f1 : Mass.checkFast 16 5 Q44B6.output tails 5 1 10 30 = true := by decide +kernel
theorem t5f2 : Mass.checkFast 16 5 Q44B6.output tails 5 2 10 30 = true := by decide +kernel
theorem pair5 : checkPair 16 5 44 10 Q44B6.output output tails 5 = true := by decide +kernel
#print axioms pair5
#print axioms t5f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B5
