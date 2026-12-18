import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B8Data
import Uniform2754PairedHighQ30B9Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B8
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 16 8 30 Q30B9.output) wideWord 0 31 1 = true := by decide +kernel
theorem w2 : runHit (sharedBroad 16 8 30 Q30B9.output) wideWord 0 31 2 = true := by decide +kernel
#print axioms w2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B8
