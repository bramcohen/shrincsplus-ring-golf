import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ34B9Data
import Uniform2754PairedHighQ34B10Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 16 9 34 Q34B10.output) wideWord 0 35 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 34 Q34B10.output wideWord 0 35 1 = true)
theorem w2 : runHit (sharedBroad 16 9 34 Q34B10.output) wideWord 0 35 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 34 Q34B10.output wideWord 0 35 2 = true)
#print axioms w2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q34B9
