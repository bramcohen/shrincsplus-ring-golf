import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail4f0 : Mass.checkFast 16 10 (fastFinish 30) tails 4 0 8 19 = true := by decide +kernel
theorem tail4f1 : Mass.checkFast 16 10 (fastFinish 30) tails 4 1 8 19 = true := by decide +kernel
theorem tail4f2 : Mass.checkFast 16 10 (fastFinish 30) tails 4 2 8 19 = true := by decide +kernel
theorem local4 : checkLocal 16 10 30 8 (fastFinish 30) output tails 4 = true := by decide +kernel
#print axioms local4
#print axioms tail4f2
#print axioms tail4f0
#print axioms tail4f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
