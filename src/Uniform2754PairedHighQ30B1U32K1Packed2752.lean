import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B1U32DataPacked2752
import Uniform2754PairedHighQ30B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t1f1 : Mass.checkFast 32 1 Q30B2.output tails 1 1 8 22 = true := by decide +kernel
theorem t1f2 : Mass.checkFast 32 1 Q30B2.output tails 1 2 8 22 = true := by decide +kernel
theorem pair1 : checkPair 32 1 30 8 Q30B2.output output tails 1 = true := by decide +kernel
#print axioms t1f1
#print axioms t1f2
#print axioms pair1
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U32
