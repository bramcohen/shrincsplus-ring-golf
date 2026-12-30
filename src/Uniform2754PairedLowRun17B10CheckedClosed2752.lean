import Uniform2754PairedLowRun17B10WClosed2752
import Uniform2754PairedLowRun17B10X0Closed2752
import Uniform2754PairedLowRun17B10X4Closed2752
import ShrinkPicks2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem localOK : ∀ i : Fin 9, test raw offers i.val 1 = true := by
  intro i
  by_cases h0 : i.val < 4
  · exact cut part0 _ (by omega) (by omega)
  exact cut part4 _ (by omega) (by omega)
#print axioms localOK

theorem result_eq : result = Free2752.layerFree (retained offers) raw :=
  ShrinkPicks.uncached localOK broadOK
#print axioms result_eq

end Alias29.PairLite.Tape.P1.Compact.ClosedRun17B10
