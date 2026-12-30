import Uniform2754PairedHighDuoKernel
import Uniform2754PairedHighQ30B9DataClosed2752
import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem w1 : runHit (sharedBroad 16 9 30 ClosedQ30B10.output) wideWord 0 31 1 = true := by decide +kernel
theorem w2 : runHit (sharedBroad 16 9 30 ClosedQ30B10.output) wideWord 0 31 2 = true := by decide +kernel
#print axioms w2
#print axioms w1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B9
