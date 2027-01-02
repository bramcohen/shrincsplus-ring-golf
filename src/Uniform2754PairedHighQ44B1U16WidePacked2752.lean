import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B1U16DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem wideOK : Mass.QW2 16 1 44 Q44B2.output wideWord := Mass.qw2_of 16 1 44 Q44B2.output wideWord
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U16
