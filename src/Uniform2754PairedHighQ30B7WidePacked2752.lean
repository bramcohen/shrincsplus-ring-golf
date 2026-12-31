import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B7DataPacked2752
import Uniform2754PairedHighQ30B8DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B7
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 16 7 30 Q30B8.output) wideWord 0 31 1 = true := by decide +kernel
theorem w2 : runHit (sharedBroad 16 7 30 Q30B8.output) wideWord 0 31 2 = true := by decide +kernel
#print axioms w1
#print axioms w2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B7
