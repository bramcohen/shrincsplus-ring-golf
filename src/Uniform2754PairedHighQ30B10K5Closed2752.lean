import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail5f0 : Mass.checkFast 16 10 (fastFinish 30) tails 5 0 8 18 = true := by decide +kernel
theorem tail5f1 : Mass.checkFast 16 10 (fastFinish 30) tails 5 1 8 18 = true := by decide +kernel
theorem tail5f2 : Mass.checkFast 16 10 (fastFinish 30) tails 5 2 8 18 = true := by decide +kernel
theorem local5 : checkLocal 16 10 30 8 (fastFinish 30) output tails 5 = true := by decide +kernel
#print axioms local5
#print axioms tail5f2
#print axioms tail5f0
#print axioms tail5f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
