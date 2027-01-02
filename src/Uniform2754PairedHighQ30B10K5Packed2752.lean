import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k5 : Mass.QK3 16 10 30 8 (fastFinish 30) output tails 5 18 :=
  Mass.qk3_of 16 10 30 8 (fastFinish 30) output tails 5 18
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
