import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail3f0 : Mass.checkFast 16 10 (fastFinish 30) tails 3 0 8 20 = true := by decide +kernel
theorem tail3f1 : Mass.checkFast 16 10 (fastFinish 30) tails 3 1 8 20 = true := by decide +kernel
theorem tail3f2 : Mass.checkFast 16 10 (fastFinish 30) tails 3 2 8 20 = true := by decide +kernel
theorem local3 : checkLocal 16 10 30 8 (fastFinish 30) output tails 3 = true := by decide +kernel
#print axioms local3
#print axioms tail3f2
#print axioms tail3f0
#print axioms tail3f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
