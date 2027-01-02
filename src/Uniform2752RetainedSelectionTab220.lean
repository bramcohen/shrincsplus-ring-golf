import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab220 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 220)

def tab220 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab220

theorem small220 : small (Uniform2752InteriorBandTariff.polynomial TK 29 220) = true := by decide +kernel

theorem table220 : table (Uniform2752InteriorBandTariff.polynomial TK 29 220) = tab220 := by decide +kernel

#print axioms small220
#print axioms table220

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
