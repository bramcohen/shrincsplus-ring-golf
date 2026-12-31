import Uniform2754PairedHighQ30B2DataPacked2752
import Uniform2754PairedHighQ30B3DataPacked2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem broad0 : runHit (sharedBroad 16 2 30 Q30B3.output) wideWord 0 31 0 = true := by decide +kernel
theorem broad1 : runHit (sharedBroad 16 2 30 Q30B3.output) wideWord 0 31 1 = true := by decide +kernel
theorem broad2 : runHit (sharedBroad 16 2 30 Q30B3.output) wideWord 0 31 2 = true := by decide +kernel
#print axioms broad0
#print axioms broad1
#print axioms broad2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B2
