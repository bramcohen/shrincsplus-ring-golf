import Uniform2754RimArithmeticDefHalf

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def shutTargetData (p : List Bool) :=
  abCompact (weightedAB 1 (2^1544) (fastRanks (halfOpen true p)))

def shutTargetBank : List Bool → List CenterAtom := shutTargetData

theorem shutTargetBank_eq (p : List Bool) : shutTargetBank p = shutTargetData p := rfl

theorem shutTargetBank_eval (p : List Bool) (c : ℕ) :
    ((shutTargetBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum =
      packedRanks (halfOpen true p) c 1 (2^1544) := by
  rw [shutTargetBank_eq]
  exact packedAB_eval (halfOpen true p) c 1 (2^1544)

#print axioms shutTargetBank_eq
#print axioms shutTargetBank_eval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
