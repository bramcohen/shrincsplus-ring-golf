import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B9DataClosed2752
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t4f1 : Mass.checkFast 16 9 ClosedQ30B10.output tails 4 1 8 19 = true := by decide +kernel
theorem t4f2 : Mass.checkFast 16 9 ClosedQ30B10.output tails 4 2 8 19 = true := by decide +kernel
theorem pair4 : checkPair 16 9 30 8 ClosedQ30B10.output output tails 4 = true := by decide +kernel
#print axioms pair4
#print axioms t4f2
#print axioms t4f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
