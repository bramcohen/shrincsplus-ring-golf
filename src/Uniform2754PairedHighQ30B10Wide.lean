import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighQ30B10Data
namespace Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem broad0 : runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 10 30 (fastFinish 30) wideWord 0 31 0 = true)
theorem broad1 : runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 10 30 (fastFinish 30) wideWord 0 31 1 = true)
theorem broad2 : runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 10 30 (fastFinish 30) wideWord 0 31 2 = true)
#print axioms broad2
end Alias29.PairLite.Tape.P2Kernel.Tile.Q30B10
