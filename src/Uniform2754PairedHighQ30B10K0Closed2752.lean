import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail0f0 : Mass.checkFast 16 10 (fastFinish 30) tails 0 0 8 23 = true := by decide +kernel
theorem tail0f1 : Mass.checkFast 16 10 (fastFinish 30) tails 0 1 8 23 = true := by decide +kernel
theorem tail0f2 : Mass.checkFast 16 10 (fastFinish 30) tails 0 2 8 23 = true := by decide +kernel
theorem local0 : checkLocal 16 10 30 8 (fastFinish 30) output tails 0 = true := by decide +kernel
#print axioms local0
#print axioms tail0f2
#print axioms tail0f0
#print axioms tail0f1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
