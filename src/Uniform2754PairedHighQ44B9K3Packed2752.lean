import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private theorem part3x0 : piece 16 9 44 10 Q44B10.output output tails 3 0 = true := by decide +kernel
private theorem part3x3 : piece 16 9 44 10 Q44B10.output output tails 3 3 = true := by decide +kernel
private theorem part3x6 : piece 16 9 44 10 Q44B10.output output tails 3 6 = true := by decide +kernel
theorem k3 : Mass.QK3 16 9 44 10 Q44B10.output output tails 3 32 :=
  Mass.qk3_of 16 9 44 10 Q44B10.output output tails 3 32 (hl := joinPieces part3x0 part3x3 part3x6)
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
