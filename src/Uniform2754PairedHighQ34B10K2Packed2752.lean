import Uniform2754PairedHighMass
import Uniform2754PairedHighQ34B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k2 : Mass.QKC3 16 10 34 8 (fastFinish 34) output tails 2 25 :=
  Mass.qkc3_of 16 10 34 8 (fastFinish 34) output tails 2 25
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B10
