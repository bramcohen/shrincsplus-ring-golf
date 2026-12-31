import Uniform2754PairedHighRunHitAppend

namespace Alias29.PairLite.Tape.P2Kernel.Step9WindowBisect

set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

private theorem firstHalf : runHit stage9 z9 56 9 2 = true := by decide +kernel
#print axioms firstHalf

private theorem secondHalf : runHit stage9 z9 65 9 2 = true := by decide +kernel
#print axioms secondHalf

theorem finalWindow : runHit stage9 z9 56 18 2 = true :=
  runHitAppend stage9 z9 56 9 9 2 firstHalf secondHalf
#print axioms finalWindow

end Alias29.PairLite.Tape.P2Kernel.Step9WindowBisect
