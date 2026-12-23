import Uniform2754IncompleteD1EighthEnd
import Uniform2754IncompleteD1MiddleFold
import Uniform2754IncompleteD1MiddleStart

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem eighthTailEq {r : Row} (hl : r.last = 8) (z : ℕ × ℕ) :
    MiddleValue r z.1 28 624 (unrestricted rankPrice r z (r.last-4)) (eighthKernel r z) := by
  have init : r.start = 0 := by rw [Row.start,Row.block,hl]; decide
  have e := eighthEndEq hl z
  rw [hl] at e
  have a := middleFoldEq (k:=32) (t:=7) (by decide) (by omega) (by omega) (by decide) e
  have b := middleFoldEq (k:=30) (t:=6) (by decide) (by omega) (by omega) (by decide) a
  have c := middleFoldEq (k:=28) (t:=5) (by decide) (by omega) (by omega) (by decide) b
  rw [show r.last-4 = 4 by omega]
  rw [unrestricted,unrestricted,unrestricted,unrestricted,unrestricted,hl]
  exact c

theorem eighthStart {u w : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (pad : 572 ≤ w)
    (z : ℕ × ℕ) :
    let r : Row := ⟨u,28,8⟩
    anchorCost rankPrice r z ≤ seedNext (seedRow r) w
      (clearSeed (unrestricted rankPrice r z (r.last-4))) / 2^256 := by
  have mem : 28 ∈ seedLoads u := by rcases hu with e|e|e <;> rw [e] <;> decide
  exact middleStart (r:=⟨u,28,8⟩) le_rfl (by change 8 ≤ 13; decide) hu le_rfl mem pad z

#print axioms eighthTailEq
#print axioms eighthStart
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
