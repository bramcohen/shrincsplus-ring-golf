import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B3DataPacked2752
import Uniform2754PairedHighQ30B4DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B3
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem wideOK : Mass.QW2 16 3 30 Q30B4.output wideWord := Mass.qw2_of 16 3 30 Q30B4.output wideWord
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B3
