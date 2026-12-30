import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B9DataClosed2752
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t3f1 : Mass.checkFast 16 9 ClosedQ30B10.output tails 3 1 8 20 = true := by decide +kernel
theorem t3f2 : Mass.checkFast 16 9 ClosedQ30B10.output tails 3 2 8 20 = true := by decide +kernel
theorem pair3 : checkPair 16 9 30 8 ClosedQ30B10.output output tails 3 = true := by decide +kernel
#print axioms pair3
#print axioms t3f2
#print axioms t3f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
