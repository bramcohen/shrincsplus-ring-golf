import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B4Data
import Uniform2754PairedHighQ34B5Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 16 4 34 Q34B5.output) wideWord 0 35 1 = true := by decide +kernel
theorem w2 : runHit (sharedBroad 16 4 34 Q34B5.output) wideWord 0 35 2 = true := by decide +kernel
#print axioms w2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B4
