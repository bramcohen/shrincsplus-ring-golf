import Uniform2754RimArithmeticDefOneCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

/-- Both primary tests are open exactly when the preceding slot was selected. -/
def lagFrom : Bool → List Bool → Pattern
  | _, [] => []
  | prev, b::bs => (b,prev,prev)::lagFrom b bs

def lag (p : List Bool) := lagFrom false p

def lagData (p : List Bool) :=
  abCompact (weightedAB 1 (2^1544) (fastRanks (lag p)))

def lagBank : List Bool → List CenterAtom := lagData

theorem lagBank_eq (p : List Bool) : lagBank p = lagData p := rfl

theorem lagBank_eval (p : List Bool) (c : ℕ) :
    ((lagBank p).map fun z => z.2.2 * (z.1 + z.2.1 * 2^1544)^c).sum =
      packedRanks (lag p) c 1 (2^1544) := by
  rw [lagBank_eq]
  exact packedAB_eval _ _ _ _

#print axioms lagBank_eq
#print axioms lagBank_eval
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.ClosedBanks
