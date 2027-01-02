import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B9DataPacked2752
import Uniform2754PairedHighQ30B10DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k1 : QK2 16 9 30 8 Q30B10.output output tails 1 22 :=
  qk2_of 16 9 30 8 Q30B10.output output tails 1 22
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B9
