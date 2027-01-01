import Uniform2754PairedHighBatchCore
namespace Alias29.PairLite.Tape.P2Kernel
open FastRows
set_option maxHeartbeats 170000000
set_option maxRecDepth 66000
set_option exponentiation.threshold 700000

theorem at3f2 : runHit segmentG z10 3 3 2 = true := by decide +kernel
#print axioms at3f2

end Alias29.PairLite.Tape.P2Kernel
