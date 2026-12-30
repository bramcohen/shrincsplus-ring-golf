import Uniform2754RimArithmeticEndLag
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def lagValue (c : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd fun p => ((lagBank p).map fun z =>
    z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum

def lagPair (c : ℕ) := (lagValue c false, lagValue c true)

def lagPairs (c : ℕ) := if c ≤ 77 then lagPair c else (0,0)

theorem lagPairs_eq (c : ℕ) (hc : c ≤ 77) : lagPairs c = lagPair c := if_pos hc

theorem lagPairs_zero (c : ℕ) (hc : 77 < c) : lagPairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms lagPairs_eq
#print axioms lagPairs_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
