import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab207 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 207)

def tab207 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab207

theorem small207 : small (Uniform2752InteriorBandTariff.polynomial TK 29 207) = true := by decide +kernel

theorem table207 : table (Uniform2752InteriorBandTariff.polynomial TK 29 207) = tab207 := by decide +kernel

#print axioms small207
#print axioms table207

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
