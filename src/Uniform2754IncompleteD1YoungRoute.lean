import Uniform2754IncompleteD1YoungFit
import Uniform2754IncompleteD1RouteSort

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def youngRoute (t : ℕ) (s : State) (m : Marks) (v : Move) : State :=
  ⟨v.center,0,v.pending,8,7,routeSorted (updated t s m v)⟩

theorem youngRouteEq {r : Row} {t : ℕ} (hl : r.last = 7) (ht : t = 5 ∨ t = 6)
    (s : State) (flags : s.flags = 8) (group : s.group = 7) (m : Marks) (v : Move) :
    target r t s m v = {youngRoute t s m v with count := s.count+v.added} := by
  have close : closing r t = false := by rcases ht with rfl|rfl <;> rw [closing,hl] <;> decide
  have bit : flag r t = 8 := by rcases ht with rfl|rfl <;> rw [flag,Row.block,hl]
  simp only [target,flags,group,bit,close,Bool.false_eq_true,if_false,youngRoute,routeSortedEq,
    show 8 ||| (8:ℕ) = 8 from rfl,ite_self]

#print axioms youngRouteEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
