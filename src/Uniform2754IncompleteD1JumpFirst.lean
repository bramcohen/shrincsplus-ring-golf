import Uniform2754IncompleteD1JumpValue
import Uniform2754IncompleteD1FirstMass
import Uniform2754IncompleteD1StepFactors

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem jumpInitial {r : Row} (hq : r.lanes ≤ 28) (short : r.last ≤ 27) (k : ℕ) :
    (rootState k).reset r 0 = ⟨k,k,false,0,jumpGroup r,{}⟩ := by
  by_cases h : r.start = 0
  · simp [rootState,State.reset,State.busy,jumpGroup,h,noGroup r short hq]
  simp [rootState,State.reset,jumpGroup,h,Ne.symm h]

theorem jumpFirst {r : Row} (hq : r.lanes ≤ 28) (short : r.last ≤ 27)
    (last : 4 ≤ r.last) (k j : ℕ) (hk : 0 < k) :
    firstTarget r k j = jumpState r k j (quietBit 0 k 0 j) [] := by
  have start : (rootState k).reset r 0 = jumpState r k k 0 [] := by
    rw [jumpInitial hq short]
    simp [jumpState,quietState,quietActive]
  have split : quietMarks (jumpState r k k 0 [])
      (quietSplit (jumpState r k k 0 []) 0 j) = {} := by
    simp [quietMarks,quietSplit,jumpState,quietState,quietActive]
  have targetEq := jumpTarget last (by decide : 0 ≤ 3) k k 0 j [] hk
  rw [split] at targetEq
  rw [firstTarget,start,show rootIdle k j = quietIdle k j by rfl,targetEq]
  simp [quietRest,quietActive]

theorem jumpFirstValue {r : Row} (lo : 1 < r.width) (hi : r.width ≤ 64)
    (hq : r.lanes ≤ 28) (short : r.last ≤ 27) (last : 4 ≤ r.last)
    (f : State → ℚ) (k j : ℕ) (hk : 0 < k) (hj : j ≤ 28) :
    jumpSteps r f 2 (firstTarget r k j) =
      jumpDot 2 j (quietBit 0 k 0 j) 0 0 (fun i => f (jumpOut r k i)) := by
  rw [jumpFirst hq short last k j hk]
  exact jumpValue lo hi last f k (quietStart k j) hj le_rfl

#print axioms jumpFirstValue
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
