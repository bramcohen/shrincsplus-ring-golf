import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B4DataPacked2752
import Uniform2754PairedHighQ44B5DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k0 : QK2 16 4 44 10 Q44B5.output output tails 0 35 :=
  qk2_of 16 4 44 10 Q44B5.output output tails 0 35
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B4
