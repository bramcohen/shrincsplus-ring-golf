import Uniform2754PairedHighMass
import Uniform2754PairedHighQ30B2DataPacked2752
import Uniform2754PairedHighQ30B3DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k1 : Mass.QKC3 16 2 30 8 Q30B3.output output tails 1 22 :=
  Mass.qkc3_of 16 2 30 8 Q30B3.output output tails 1 22
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
