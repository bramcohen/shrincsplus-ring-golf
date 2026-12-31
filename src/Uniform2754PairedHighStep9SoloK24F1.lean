import Uniform2754PairedHighRunHitAppend

namespace Alias29.PairLite.Tape.P2Kernel.Step9SoloK24F1

set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem s9k24f1 : runHit stage9 z9 24 9 1 = true := by decide +kernel
#print axioms s9k24f1

end Alias29.PairLite.Tape.P2Kernel.Step9SoloK24F1
