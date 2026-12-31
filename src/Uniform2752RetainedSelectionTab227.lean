import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab227 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 227)

def tab227 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab227

theorem small227 : small (Uniform2752InteriorBandTariff.polynomial TK 29 227) = true := by decide +kernel

theorem table227 : table (Uniform2752InteriorBandTariff.polynomial TK 29 227) = tab227 := by decide +kernel

#print axioms small227
#print axioms table227

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
