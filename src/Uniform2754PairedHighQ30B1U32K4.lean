import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B1U32Data
import Uniform2754PairedHighQ30B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t4f1 : Mass.checkFast 32 1 Q30B2.output tails 4 1 8 19 = true := by decide +kernel
theorem t4f2 : Mass.checkFast 32 1 Q30B2.output tails 4 2 8 19 = true := by decide +kernel
theorem pair4 : checkPair 32 1 30 8 Q30B2.output output tails 4 = true := by decide +kernel
#print axioms pair4
#print axioms t4f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U32
