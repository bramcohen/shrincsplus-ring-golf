import Uniform2754RimArithmeticCenterProof
import Uniform2754RimArithmeticScaleBanks
import Uniform2754RimArithmeticEndPool
import Uniform2754RimArithmeticScaleCenter

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool

/-- Evaluate exact two-slot banks with the packed rank and signed dot operations.
The bank proof permits subcomputations to be checked separately. -/
def replayBlock {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments) :
    Moments := fun u c h =>
  ((grouped (B.val u)).map fun z => ((grouped z.2).map fun w =>
    ((grouped (K.val w.1)).map fun k =>
      packedApplyKernel (z.1++k.1) (combined A T w.2 k.2) c h).sum).sum).sum

theorem replayBlock_eq {H : ℕ} (B : Bank H) (K : Bank (H-2)) (A : ℕ) (T : Moments) :
    replayBlock B K A T = joinedPool B K A T := by
  funext u c h
  simp only [replayBlock,packedApplyKernel_eq,joinedPool,continueAt]

def guardTable : Moments := fun u c h =>
  if h = 0 ∧ c ≤ 78 then centerValues[c]?.getD 0 else guards u c h

theorem guardTable_eq : guardTable = guards := by
  funext u c h
  unfold guardTable
  split
  · next hp =>
    rw [hp.1,guards_center,centerGuard_eq _ hp.2]
  · rfl

def replay (c h : ℕ) : ℤ :=
  replayBlock bank9 bank7 179 (replayBlock bank5 bank3 56 guardTable) (0,0) c h

theorem replay_eq (c h : ℕ) : replay c h = numerator c h := by
  simp only [replay,guardTable_eq,replayBlock_eq,numerator_joined]

#print axioms replay_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
