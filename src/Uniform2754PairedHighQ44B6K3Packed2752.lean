import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B6DataPacked2752
import Uniform2754PairedHighQ44B7DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B6
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k3 : QK2 16 6 44 10 Q44B7.output output tails 3 32 :=
  qk2_of 16 6 44 10 Q44B7.output output tails 3 32
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B6
