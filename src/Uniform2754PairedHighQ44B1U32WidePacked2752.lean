import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ44B1U32DataPacked2752
import Uniform2754PairedHighQ44B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U32
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 32 1 44 Q44B2.output) wideWord 0 45 1 = true := by decide +kernel
theorem w2 : runHit (sharedBroad 32 1 44 Q44B2.output) wideWord 0 45 2 = true := by decide +kernel
#print axioms w1
#print axioms w2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U32
