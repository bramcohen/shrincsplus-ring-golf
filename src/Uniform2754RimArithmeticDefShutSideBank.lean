import Uniform2754RimArithmeticDefHalf

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def shutSideData (p : List Bool) :=
  abCompact (weightedAB 1 (2^1544) (fastRanks (halfOpen false p)))

def shutSideBank : List Bool → List CenterAtom := shutSideData

theorem shutSideBank_eq (p : List Bool) : shutSideBank p = shutSideData p := rfl

theorem shutSideBank_eval (p : List Bool) (c : ℕ) :
    ((shutSideBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum =
      packedRanks (halfOpen false p) c 1 (2^1544) := by
  rw [shutSideBank_eq]
  exact packedAB_eval (halfOpen false p) c 1 (2^1544)

#print axioms shutSideBank_eq
#print axioms shutSideBank_eval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
