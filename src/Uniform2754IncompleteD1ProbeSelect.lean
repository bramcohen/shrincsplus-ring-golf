import Uniform2754IncompleteD1ProbeSparse
import Uniform2754IncompleteD1ProbePacked
import Uniform2754IncompleteD1ProbeSupport

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def needsProbe (k i : ℕ) : Bool := i < 2 || (i == k+1 && 1 ≤ k && k ≤ 3)

def selectedProbe (r : Row) (t : ℕ) (s : State) (h a w cols x : ℕ) (v : Move) (i : ℕ) :=
  if needsProbe v.center i then sparseProbe r t s.center h a v.check w cols x i else 0

theorem selectPay (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h a w cols x d : ℕ) (v : Move) (ha : a ≤ activeLimit (t%4)) :
    packedProbeOut r t f s h a w cols x d v =
      ∑ i ∈ range 5, (digit w d (selectedProbe r t s h a w cols x v i) : ℚ) *
        probePay r (t+1) f ((target r t s {} v).reset r (t+1)) i := by
  have center : ((target r t s {} v).reset r (t+1)).center = v.center := by
    unfold State.reset
    split <;> rfl
  apply sum_congr rfl
  intro i _
  unfold selectedProbe
  split
  · rw [sparseProbeEq _ _ _ _ _ _ _ _ _ _ ha]
  next no =>
    simp [needsProbe] at no
    rw [probePayZero _ _ _ _ _ (by omega) (by rw [center]; omega),mul_zero,mul_zero]

#print axioms selectPay
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
