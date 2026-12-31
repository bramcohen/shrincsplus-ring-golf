import Uniform2754RimArithmeticDefShutTargetBank
import Uniform2754RimArithmeticEndKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def shutTargetPacked (c : ℕ) (odd : Bool) : ℕ :=
  polar 4 odd fun p => ((shutTargetBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum

def shutTargetPair (c : ℕ) := (shutTargetPacked c false,shutTargetPacked c true)

def shutTargetPairs (c : ℕ) := if c ≤ 77 then shutTargetPair c else (0,0)

theorem shutTargetPairs_eq (c : ℕ) (hc : c ≤ 77) : shutTargetPairs c = shutTargetPair c := if_pos hc

theorem shutTargetPairs_zero (c : ℕ) (hc : 77 < c) : shutTargetPairs c = (0,0) :=
  if_neg (Nat.not_le.mpr hc)

#print axioms shutTargetPairs_eq
#print axioms shutTargetPairs_zero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedTables
