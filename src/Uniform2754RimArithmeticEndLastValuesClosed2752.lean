import Uniform2754RimArithmeticDefCompress
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def lastValue (c : ℕ) (odd : Bool) : ℕ :=
  polar 3 odd fun p => ((abCompressed (p++[true])).map fun z =>
    z.2.2 * (z.1 + z.2.1 * 2^1300)^c).sum

def lastPair (c : ℕ) := (lastValue c false, lastValue c true)

def lastPairs (c : ℕ) := if c ≤ 78 then lastPair c else (0,0)

theorem lastPairs_eq (c : ℕ) (hc : c ≤ 78) : lastPairs c = lastPair c := if_pos hc

theorem lastPairs_zero (c : ℕ) (hc : 78 < c) : lastPairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms lastPairs_eq
#print axioms lastPairs_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
