import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B1U16Data
import Uniform2754PairedHighQ34B2Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 16 1 34 Q34B2.output) wideWord 0 35 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 1 34 Q34B2.output wideWord 0 35 1 = true)
theorem w2 : runHit (sharedBroad 16 1 34 Q34B2.output) wideWord 0 35 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 1 34 Q34B2.output wideWord 0 35 2 = true)
#print axioms w2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B1U16
