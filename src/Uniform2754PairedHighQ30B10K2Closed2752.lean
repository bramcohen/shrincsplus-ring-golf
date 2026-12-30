import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail2f0 : Mass.checkFast 16 10 (fastFinish 30) tails 2 0 8 21 = true := by decide +kernel
theorem tail2f1 : Mass.checkFast 16 10 (fastFinish 30) tails 2 1 8 21 = true := by decide +kernel
theorem tail2f2 : Mass.checkFast 16 10 (fastFinish 30) tails 2 2 8 21 = true := by decide +kernel
theorem local2 : checkLocal 16 10 30 8 (fastFinish 30) output tails 2 = true := by decide +kernel
#print axioms local2
#print axioms tail2f2
#print axioms tail2f0
#print axioms tail2f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
