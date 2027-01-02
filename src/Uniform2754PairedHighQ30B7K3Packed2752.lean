import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B7DataPacked2752
import Uniform2754PairedHighQ30B8DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B7
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k3 : QK2 16 7 30 8 Q30B8.output output tails 3 20 :=
  qk2_of 16 7 30 8 Q30B8.output output tails 3 20
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B7
