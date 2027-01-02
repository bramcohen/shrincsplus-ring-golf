import Uniform2754PairedHighMass
import Uniform2754PairedHighQ34B1U64DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem k4 : Mass.QKC3 64 1 34 8 Q34B2.output output tails 4 23 :=
  Mass.qkc3_of 64 1 34 8 Q34B2.output output tails 4 23
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
