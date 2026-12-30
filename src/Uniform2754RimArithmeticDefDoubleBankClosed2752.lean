import Uniform2754RimArithmeticDefOneCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def doubleData (p : List Bool) :=
  abCompact (weightedAB 2 (2^1544) (fastRanks (opened p)))

def doubleBank : List Bool → List CenterAtom := doubleData

theorem doubleBank_eq (p : List Bool) : doubleBank p = doubleData p := rfl

theorem doubleBank_eval (p : List Bool) (c : ℕ) :
    ((doubleBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum =
      packedRanks (opened p) c 2 (2^1544) := by
  rw [doubleBank_eq]
  exact packedAB_eval (opened p) c 2 (2^1544)

#print axioms doubleBank_eq
#print axioms doubleBank_eval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
