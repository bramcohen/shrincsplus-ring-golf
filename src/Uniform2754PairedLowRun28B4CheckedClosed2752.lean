import Uniform2754PairedLowRun28B4WClosed2752
import Uniform2754PairedLowRun28B4X0Closed2752
import Uniform2754PairedLowRun28B4X1Closed2752
import Uniform2754PairedLowRun28B4X2Closed2752
import Uniform2754PairedLowRun28B4X4Closed2752
import Uniform2754PairedLowRun28B4X5Closed2752
import Uniform2754PairedLowRun28B4X6Closed2752
import Uniform2754PairedLowRun28B4X7Closed2752
import Uniform2754PairedLowRun28B4X8Closed2752
import ShrinkPicks2752

namespace Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000

theorem localOK : ∀ i : Fin 9, test raw offers i.val 1 = true := by
  intro i
  by_cases h0 : i.val < 1
  · exact cut part0 _ (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact cut part1 _ (by omega) (by omega)
  by_cases h2 : i.val < 4
  · exact cut part2 _ (by omega) (by omega)
  by_cases h4 : i.val < 5
  · exact cut part4 _ (by omega) (by omega)
  by_cases h5 : i.val < 6
  · exact cut part5 _ (by omega) (by omega)
  by_cases h6 : i.val < 7
  · exact cut part6 _ (by omega) (by omega)
  by_cases h7 : i.val < 8
  · exact cut part7 _ (by omega) (by omega)
  exact cut part8 _ (by omega) (by omega)
#print axioms localOK

theorem result_eq : result = Free2752.layerFree (retained offers) raw :=
  ShrinkPicks.uncached localOK broadOK
#print axioms result_eq

end Alias29.PairLite.Tape.P1.Compact.ClosedRun28B4
