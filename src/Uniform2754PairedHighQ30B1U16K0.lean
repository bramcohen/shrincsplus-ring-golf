import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B1U16Data
import Uniform2754PairedHighQ30B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t0f1 : Mass.checkFast 16 1 Q30B2.output tails 0 1 8 23 = true := by decide +kernel
theorem t0f2 : Mass.checkFast 16 1 Q30B2.output tails 0 2 8 23 = true := by decide +kernel
theorem pair0 : checkPair 16 1 30 8 Q30B2.output output tails 0 = true := by decide +kernel
#print axioms pair0
#print axioms t0f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
