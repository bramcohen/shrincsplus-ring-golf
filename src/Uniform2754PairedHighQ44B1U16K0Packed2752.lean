import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B1U16DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k0 : QK2 16 1 44 10 Q44B2.output output tails 0 35 :=
  qk2_of 16 1 44 10 Q44B2.output output tails 0 35
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
