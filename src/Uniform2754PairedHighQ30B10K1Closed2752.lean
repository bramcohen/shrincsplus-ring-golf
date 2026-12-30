import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail1f0 : Mass.checkFast 16 10 (fastFinish 30) tails 1 0 8 22 = true := by decide +kernel
theorem tail1f1 : Mass.checkFast 16 10 (fastFinish 30) tails 1 1 8 22 = true := by decide +kernel
theorem tail1f2 : Mass.checkFast 16 10 (fastFinish 30) tails 1 2 8 22 = true := by decide +kernel
theorem local1 : checkLocal 16 10 30 8 (fastFinish 30) output tails 1 = true := by decide +kernel
#print axioms local1
#print axioms tail1f2
#print axioms tail1f0
#print axioms tail1f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
