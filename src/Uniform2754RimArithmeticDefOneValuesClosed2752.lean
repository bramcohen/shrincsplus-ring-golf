import Uniform2754RimArithmeticDefOneBank
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def onePacked (c : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd fun p => ((oneBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum

def onePair (c : ℕ) := (onePacked c false,onePacked c true)

def onePairs (c : ℕ) := if c ≤ 77 then onePair c else (0,0)

theorem onePairs_eq (c : ℕ) (hc : c ≤ 77) : onePairs c = onePair c := if_pos hc

theorem onePairs_zero (c : ℕ) (hc : 77 < c) : onePairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms onePairs_eq
#print axioms onePairs_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
