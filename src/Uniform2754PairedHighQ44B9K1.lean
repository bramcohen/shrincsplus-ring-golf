import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9Data
import Uniform2754PairedHighQ44B10Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem tail1f0 : Mass.checkFast 16 9 Q44B10.output tails 1 0 10 34 = true := by decide +kernel
theorem tail1f1 : Mass.checkFast 16 9 Q44B10.output tails 1 1 10 34 = true := by decide +kernel
theorem tail1f2 : Mass.checkFast 16 9 Q44B10.output tails 1 2 10 34 = true := by decide +kernel
theorem local1 : checkLocal 16 9 44 10 Q44B10.output output tails 1 = true := by decide +kernel
#print axioms local1
#print axioms tail1f2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
