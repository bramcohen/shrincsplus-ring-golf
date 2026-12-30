import Uniform2754PairedLowRun17B10CheckedClosed2752
import Uniform2754PairedLowRun17B10

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem agrees
    (h : ∀ i : Fin 9, test Run17B10.raw Run17B10.offers i.val 1 = true)
    (w : wideTest 17 Run17B10.raw Run17B10.enormous = true)
    (hp : retained offers = retained Run17B10.offers) :
    result = Run17B10.result :=
  ShrinkPicks.same_layer localOK broadOK h w hp
#print axioms agrees

end Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
