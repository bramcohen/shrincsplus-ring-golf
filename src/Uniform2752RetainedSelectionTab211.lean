import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab211 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 211)

def tab211 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab211

theorem small211 : small (Uniform2752InteriorBandTariff.polynomial TK 29 211) = true := by decide +kernel

theorem table211 : table (Uniform2752InteriorBandTariff.polynomial TK 29 211) = tab211 := by decide +kernel

#print axioms small211
#print axioms table211

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
