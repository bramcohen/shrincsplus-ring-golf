import Uniform2754PairedLowProfile17B7
import Uniform2754PairedLowTrim
import Uniform2754PairedLowRun10B3
set_option autoImplicit false

/- Cost test for the table `Run10B2.offers`, without importing it: five of its 453 stored values are proved
directly as values of `raw`, each as its own theorem for timing. Minimal imports: Profile17B7 (the
`data` table), PairedLowTrim (`trimStage`) and Run10B3 (`result`, the `source`). Each literal is the table
digit, that is the value plus one. -/
namespace Alias29.PairLite.Tape.P1.Compact.Run10B2Cost
open FastRows Alias29.PairLite.Tape.P1
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

def raw := trimStage Profile17B7.data 10 8 2 Run10B3.result

theorem p000_f0k1 : raw false 0 1 0 0 0 + 1 = 83043628188965342691080936 := by decide +kernel
theorem p260_f0k1 : raw false 0 1 2 6 0 + 1 = 239358927142635938910869398 := by decide +kernel
theorem p340_f0k2 : raw false 0 2 3 4 0 + 1 = 14513300584548920818962153782 := by decide +kernel
theorem p510_f2k3 : raw false 2 3 5 1 0 + 1 = 2464732391735339639841879485 := by decide +kernel
theorem p000_f2k5 : raw false 2 5 0 0 0 + 1 = 6339805848667935864787492209 := by decide +kernel

end Alias29.PairLite.Tape.P1.Compact.Run10B2Cost
