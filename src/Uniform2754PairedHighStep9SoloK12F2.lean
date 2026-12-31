import Uniform2754PairedHighRunHitAppend

namespace Alias29.PairLite.Tape.P2Kernel.Step9SoloK12F2

set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem s9k12f2 : runHit stage9 z9 12 6 2 = true := by decide +kernel
#print axioms s9k12f2

end Alias29.PairLite.Tape.P2Kernel.Step9SoloK12F2
