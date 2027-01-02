import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 10 (fastFinish 44) tails 1 f 10 34 = true
theorem tail1f0 : T 0 := by decide +kernel
theorem tail1f1 : T 1 := by decide +kernel
theorem tail1f2 : T 2 := by decide +kernel
theorem part1x0 : piece 16 10 44 10 (fastFinish 44) output tails 1 0 = true := by decide +kernel
theorem part1x3 : piece 16 10 44 10 (fastFinish 44) output tails 1 3 = true := by decide +kernel
theorem part1x6 : piece 16 10 44 10 (fastFinish 44) output tails 1 6 = true := by decide +kernel
theorem local1 : checkLocal 16 10 44 10 (fastFinish 44) output tails 1 = true := joinPieces part1x0 part1x3 part1x6
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
