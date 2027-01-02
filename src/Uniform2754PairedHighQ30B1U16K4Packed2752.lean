import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B1U16DataPacked2752
import Uniform2754PairedHighQ30B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k4 : QK2 16 1 30 8 Q30B2.output output tails 4 19 :=
  qk2_of 16 1 30 8 Q30B2.output output tails 4 19
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B1U16
