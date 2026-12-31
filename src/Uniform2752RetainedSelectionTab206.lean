import Uniform2752RetainedSelectionCheck
import Mathlib.Tactic.Eval

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
open Uniform2752InteriorBandTariffCheck (TK)
set_option maxRecDepth 100000

def computeTab206 : List (List ℕ × List (ℕ × List ℕ)) :=
  table (Uniform2752InteriorBandTariff.polynomial TK 29 206)

def tab206 : List (List ℕ × List (ℕ × List ℕ)) := eval% computeTab206

theorem small206 : small (Uniform2752InteriorBandTariff.polynomial TK 29 206) = true := by decide +kernel

theorem table206 : table (Uniform2752InteriorBandTariff.polynomial TK 29 206) = tab206 := by decide +kernel

#print axioms small206
#print axioms table206

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
