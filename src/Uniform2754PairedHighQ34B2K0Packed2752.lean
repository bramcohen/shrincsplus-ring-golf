import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B2DataPacked2752
import Uniform2754PairedHighQ34B3DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k0 : QK2 16 2 34 8 Q34B3.output output tails 0 27 :=
  qk2_of 16 2 34 8 Q34B3.output output tails 0 27
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B2
