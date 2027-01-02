import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab208 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 208)

def tab208 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab208

theorem small208 : small (Uniform2752InteriorBandTariff.polynomial TK 29 208) = true := by decide +kernel

theorem table208 : table (Uniform2752InteriorBandTariff.polynomial TK 29 208) = tab208 := by decide +kernel

#print axioms small208
#print axioms table208

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
