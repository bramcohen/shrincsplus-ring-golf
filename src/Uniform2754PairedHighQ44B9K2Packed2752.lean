import Uniform2754PairedHighSplit
import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
private theorem part2x0 : piece 16 9 44 10 Q44B10.output output tails 2 0 = true := by decide +kernel
private theorem part2x3 : piece 16 9 44 10 Q44B10.output output tails 2 3 = true := by decide +kernel
private theorem part2x6 : piece 16 9 44 10 Q44B10.output output tails 2 6 = true := by decide +kernel
theorem k2 : Mass.QK3 16 9 44 10 Q44B10.output output tails 2 33 :=
  Mass.qk3_of 16 9 44 10 Q44B10.output output tails 2 33 (hl := joinPieces part2x0 part2x3 part2x6)
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
