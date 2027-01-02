import Uniform2754PairedHighMass
import Uniform2754PairedHighSplit
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private theorem part5x0 : piece 16 10 44 10 (fastFinish 44) output tails 5 0 = true := by decide +kernel
private theorem part5x3 : piece 16 10 44 10 (fastFinish 44) output tails 5 3 = true := by decide +kernel
private theorem part5x6 : piece 16 10 44 10 (fastFinish 44) output tails 5 6 = true := by decide +kernel
theorem k5 : Mass.QKC3 16 10 44 10 (fastFinish 44) output tails 5 30 :=
  Mass.qkc3_of 16 10 44 10 (fastFinish 44) output tails 5 30 (hl := joinPieces part5x0 part5x3 part5x6)
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B10
