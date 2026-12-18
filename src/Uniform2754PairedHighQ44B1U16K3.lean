import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B1U16Data
import Uniform2754PairedHighQ44B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t3f1 : Mass.checkFast 16 1 Q44B2.output tails 3 1 10 32 = true := by decide +kernel
theorem t3f2 : Mass.checkFast 16 1 Q44B2.output tails 3 2 10 32 = true := by decide +kernel
theorem pair3 : checkPair 16 1 44 10 Q44B2.output output tails 3 = true := by decide +kernel
#print axioms pair3
#print axioms t3f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
