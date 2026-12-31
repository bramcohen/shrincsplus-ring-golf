import Uniform2754PairedHighQ34B1U64DataPacked2752
import Uniform2754PairedHighQ34B2DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem broad0 : runHit (sharedBroad 64 1 34 Q34B2.output) wideWord 0 35 0 = true := by decide +kernel
theorem broad1 : runHit (sharedBroad 64 1 34 Q34B2.output) wideWord 0 35 1 = true := by decide +kernel
theorem broad2 : runHit (sharedBroad 64 1 34 Q34B2.output) wideWord 0 35 2 = true := by decide +kernel
#print axioms broad0
#print axioms broad1
#print axioms broad2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U64
