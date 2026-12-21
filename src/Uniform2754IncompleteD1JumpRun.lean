import Uniform2754IncompleteD1JumpPass
import Uniform2754IncompleteD1JumpRoom
import Uniform2754IncompleteD1JumpTable
import Uniform2754IncompleteD1MassPass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem jumpRest (r : Row) (last : 4 ≤ r.last) (z : ℕ × ℕ) :
    unrestricted rankPrice r z r.last =
      jumpSteps r (unrestricted rankPrice r z (r.last-3)) 2 := by
  have eq (t : ℕ) (ht : t < r.last) :
      unrestricted rankPrice r z (r.last-t) =
        step rankPrice r (t+1) (unrestricted rankPrice r z (r.last-(t+1))) := by
    rw [show r.last-t = r.last-(t+1)+1 by omega,unrestricted,
      show r.last-(r.last-(t+1)) = t+1 by omega]
  have e := eq 0 (by omega)
  rw [Nat.sub_zero] at e
  rw [e,eq 1 (by omega),eq 2 (by omega)]
  rfl

def jumpMatrix (r : Row) := matrixEval r.lanes (r.lanes+1) (jumpOut r) (jumpFields jumpTable r)

theorem jumpAnchor {r : Row} (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤
      jumpMatrix r (unrestricted rankPrice r z (r.last-3)) / 2^256 := by
  have hw : 0 < r.width := by omega
  refine (root_bound r hw _ (MassPass.nn rankPrice r z (r.last+1))).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [unrestricted,Nat.sub_self]
  refine (firstPass hq hu (by omega) _ (MassPass.nn rankPrice r z r.last)).trans ?_
  rw [jumpRest r last z]
  exact jumpPass jumpTableEq (by omega) (by omega) hq short last _
    (MassPass.nn rankPrice r z (r.last-3)) (jumpReady hq hu)

#print axioms jumpAnchor
#print axioms jumpRest
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
