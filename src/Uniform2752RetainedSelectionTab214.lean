import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab214 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 214)

def tab214 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab214

theorem small214 : small (Uniform2752InteriorBandTariff.polynomial TK 29 214) = true := by decide +kernel

theorem table214 : table (Uniform2752InteriorBandTariff.polynomial TK 29 214) = tab214 := by decide +kernel

#print axioms small214
#print axioms table214

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
