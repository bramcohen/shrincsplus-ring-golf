import Uniform2754RimArithmeticDefShutSideBank
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def shutSidePacked (c : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd fun p => ((shutSideBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum

def shutSidePair (c : ℕ) := (shutSidePacked c false,shutSidePacked c true)

def shutSidePairs (c : ℕ) := if c ≤ 77 then shutSidePair c else (0,0)

theorem shutSidePairs_eq (c : ℕ) (hc : c ≤ 77) : shutSidePairs c = shutSidePair c := if_pos hc

theorem shutSidePairs_zero (c : ℕ) (hc : 77 < c) : shutSidePairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms shutSidePairs_eq
#print axioms shutSidePairs_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
