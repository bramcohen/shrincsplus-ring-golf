import Uniform2754PairedHighRunHitAppend

namespace Alias29.PairLite.Tape.P2Kernel.Step9SoloK18F1

set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem s9k18f1 : runHit stage9 z9 18 6 1 = true := by decide +kernel
#print axioms s9k18f1

end Alias29.PairLite.Tape.P2Kernel.Step9SoloK18F1
