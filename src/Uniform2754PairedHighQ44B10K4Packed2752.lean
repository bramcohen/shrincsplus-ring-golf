import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 10 (fastFinish 44) tails 4 f 10 31 = true
theorem tail4f0 : T 0 := by decide +kernel
theorem tail4f1 : T 1 := by decide +kernel
theorem tail4f2 : T 2 := by decide +kernel
theorem part4x0 : piece 16 10 44 10 (fastFinish 44) output tails 4 0 = true := by decide +kernel
theorem part4x3 : piece 16 10 44 10 (fastFinish 44) output tails 4 3 = true := by decide +kernel
theorem part4x6 : piece 16 10 44 10 (fastFinish 44) output tails 4 6 = true := by decide +kernel
theorem local4 : checkLocal 16 10 44 10 (fastFinish 44) output tails 4 = true := joinPieces part4x0 part4x3 part4x6
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
