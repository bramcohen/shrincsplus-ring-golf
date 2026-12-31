import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab209 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 209)

def tab209 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab209

theorem small209 : small (Uniform2752InteriorBandTariff.polynomial TK 29 209) = true := by decide +kernel

theorem table209 : table (Uniform2752InteriorBandTariff.polynomial TK 29 209) = tab209 := by decide +kernel

#print axioms small209
#print axioms table209

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
