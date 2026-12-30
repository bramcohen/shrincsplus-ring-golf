import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B9DataClosed2752
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem t5f1 : Mass.checkFast 16 9 ClosedQ30B10.output tails 5 1 8 18 = true := by decide +kernel
theorem t5f2 : Mass.checkFast 16 9 ClosedQ30B10.output tails 5 2 8 18 = true := by decide +kernel
theorem pair5 : checkPair 16 9 30 8 ClosedQ30B10.output output tails 5 = true := by decide +kernel
#print axioms pair5
#print axioms t5f2
#print axioms t5f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
