import Uniform2754PairedHighMass
import Uniform2754PairedHighQ44B9DataPacked2752
import Uniform2754PairedHighQ44B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k0 : Mass.QK3 16 9 44 10 Q44B10.output output tails 0 35 :=
  Mass.qk3_of 16 9 44 10 Q44B10.output output tails 0 35
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B9
