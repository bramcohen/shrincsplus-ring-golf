import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B8DataPacked2752
import Uniform2754PairedHighQ44B9DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B8
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t5f1 : Mass.checkFast 16 8 Q44B9.output tails 5 1 10 30 = true := by decide +kernel
theorem t5f2 : Mass.checkFast 16 8 Q44B9.output tails 5 2 10 30 = true := by decide +kernel
theorem pair5 : checkPair 16 8 44 10 Q44B9.output output tails 5 = true := by decide +kernel
#print axioms t5f1
#print axioms t5f2
#print axioms pair5
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B8
