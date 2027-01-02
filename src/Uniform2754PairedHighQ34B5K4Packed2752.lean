import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B5DataPacked2752
import Uniform2754PairedHighQ34B6DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k4 : QK2 16 5 34 8 Q34B6.output output tails 4 23 :=
  qk2_of 16 5 34 8 Q34B6.output output tails 4 23
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B5
