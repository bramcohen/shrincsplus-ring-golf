import Uniform2754PairedLowRun28B4CheckedClosed2752
import Uniform2754PairedLowRun28B4

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem agrees
    (h : ∀ i : Fin 9, test Run28B4.raw Run28B4.offers i.val 1 = true)
    (w : wideTest 28 Run28B4.raw Run28B4.enormous = true)
    (hp : retained offers = retained Run28B4.offers) :
    result = Run28B4.result :=
  ShrinkPicks.same_layer localOK broadOK h w hp
#print axioms agrees

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
