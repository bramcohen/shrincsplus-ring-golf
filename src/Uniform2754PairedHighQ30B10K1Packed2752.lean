import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 10 (fastFinish 30) tails 1 f 8 22 = true
theorem tail1f0 : T 0 := by decide +kernel
theorem tail1f1 : T 1 := by decide +kernel
theorem tail1f2 : T 2 := by decide +kernel
theorem local1 : checkLocal 16 10 30 8 (fastFinish 30) output tails 1 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
