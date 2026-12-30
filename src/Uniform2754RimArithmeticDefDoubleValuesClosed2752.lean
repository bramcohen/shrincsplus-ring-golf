import Uniform2754RimArithmeticDefDoubleBank
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def doublePacked (c : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd fun p => ((doubleBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum

def doublePair (c : ℕ) := (doublePacked c false,doublePacked c true)

def doublePairs (c : ℕ) := if c ≤ 76 then doublePair c else (0,0)

theorem doublePairs_eq (c : ℕ) (hc : c ≤ 76) : doublePairs c = doublePair c := if_pos hc

theorem doublePairs_zero (c : ℕ) (hc : 76 < c) : doublePairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms doublePairs_eq
#print axioms doublePairs_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
