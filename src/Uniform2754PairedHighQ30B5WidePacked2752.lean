import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B5DataPacked2752
import Uniform2754PairedHighQ30B6DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B5
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem wideOK : Mass.QW2 16 5 30 Q30B6.output wideWord := Mass.qw2_of 16 5 30 Q30B6.output wideWord
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B5
