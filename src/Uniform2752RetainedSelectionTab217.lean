import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab217 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 217)

def tab217 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab217

theorem small217 : small (Uniform2752InteriorBandTariff.polynomial TK 29 217) = true := by decide +kernel

theorem table217 : table (Uniform2752InteriorBandTariff.polynomial TK 29 217) = tab217 := by decide +kernel

#print axioms small217
#print axioms table217

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
