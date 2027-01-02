import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighQ44B1U64Data
import Uniform2754PairedHighQ44B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem broad0 : runHit (sharedBroad 64 1 44 Q44B2.output) wideWord 0 45 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 44 Q44B2.output wideWord 0 45 0 = true)
theorem broad1 : runHit (sharedBroad 64 1 44 Q44B2.output) wideWord 0 45 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 44 Q44B2.output wideWord 0 45 1 = true)
theorem broad2 : runHit (sharedBroad 64 1 44 Q44B2.output) wideWord 0 45 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 44 Q44B2.output wideWord 0 45 2 = true)
#print axioms broad2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q44B1U64
