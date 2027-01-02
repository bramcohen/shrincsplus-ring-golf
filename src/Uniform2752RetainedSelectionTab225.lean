import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab225 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 225)

def tab225 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab225

theorem small225 : small (Uniform2752InteriorBandTariff.polynomial TK 29 225) = true := by decide +kernel

theorem table225 : table (Uniform2752InteriorBandTariff.polynomial TK 29 225) = tab225 := by decide +kernel

#print axioms small225
#print axioms table225

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
