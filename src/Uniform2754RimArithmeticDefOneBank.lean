import Uniform2754RimArithmeticDefOneCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def oneData (p : List Bool) :=
  abCompact (weightedAB 1 (2^1544) (fastRanks (opened p)))

def oneBank : List Bool → List CenterAtom := oneData

theorem oneBank_eq (p : List Bool) : oneBank p = oneData p := rfl

theorem oneBank_eval (p : List Bool) (c : ℕ) :
    ((oneBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum =
      packedRanks (opened p) c 1 (2^1544) := by
  rw [oneBank_eq]
  exact packedAB_eval (opened p) c 1 (2^1544)

#print axioms oneBank_eq
#print axioms oneBank_eval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
