import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 9 Q44B10.output tails 0 f 10 35 = true
theorem tail0f0 : T 0 := by decide +kernel
theorem tail0f1 : T 1 := by decide +kernel
theorem tail0f2 : T 2 := by decide +kernel
theorem local0 : checkLocal 16 9 44 10 Q44B10.output output tails 0 = true := by decide +kernel
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
