import Uniform2754PairedHighQ30B10DataClosed2752
namespace Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
set_option maxHeartbeats 460000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 1100000
theorem broad0 : runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 0 = true := by decide +kernel
theorem broad1 : runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 1 = true := by decide +kernel
theorem broad2 : runHit (sharedBroad 16 10 30 (fastFinish 30)) wideWord 0 31 2 = true := by decide +kernel
#print axioms broad2
#print axioms broad0
#print axioms broad1
end Alias29.PairLite.Tape.P2Kernel.Tile.ClosedQ30B10
