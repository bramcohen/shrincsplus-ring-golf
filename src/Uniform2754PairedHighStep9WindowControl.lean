import Uniform2754PairedHighRunHitAppend

namespace Alias29.PairLite.Tape.P2Kernel.Step9WindowControl

set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

theorem finalWindow : runHit stage9 z9 56 18 2 = true := by decide +kernel
#print axioms finalWindow

end Alias29.PairLite.Tape.P2Kernel.Step9WindowControl
