import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private abbrev T (f : Nat) := Mass.checkFast 16 10 (fastFinish 44) tails 0 f 10 35 = true
theorem tail0f0 : T 0 := by decide +kernel
theorem tail0f1 : T 1 := by decide +kernel
theorem tail0f2 : T 2 := by decide +kernel
theorem part0x0 : piece 16 10 44 10 (fastFinish 44) output tails 0 0 = true := by decide +kernel
theorem part0x3 : piece 16 10 44 10 (fastFinish 44) output tails 0 3 = true := by decide +kernel
theorem part0x6 : piece 16 10 44 10 (fastFinish 44) output tails 0 6 = true := by decide +kernel
theorem local0 : checkLocal 16 10 44 10 (fastFinish 44) output tails 0 = true := joinPieces part0x0 part0x3 part0x6
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
