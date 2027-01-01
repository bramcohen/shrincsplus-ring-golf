import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab224 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 224)

def tab224 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab224

theorem small224 : small (Uniform2752InteriorBandTariff.polynomial TK 29 224) = true := by decide +kernel

theorem table224 : table (Uniform2752InteriorBandTariff.polynomial TK 29 224) = tab224 := by decide +kernel

#print axioms small224
#print axioms table224

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
