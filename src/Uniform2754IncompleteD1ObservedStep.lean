import Uniform2754IncompleteD1FixedChild

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x x' : Ticket}
variable {y y' : Fin n → Ticket} {b b' : Trace n j} {c : Choice n}
variable {H : Conditions n} {e : Frame.Exposure k t u} {z : TurnCase n}

theorem nextFixed (hi : t < 46)
    (fixed : ∀ i ∈ busySet e, FixedAt k t (u.H i))
    (ready : ∀ i ∈ affected c, Exposed k t (z.lanes e.waiting u.H e.activeSet t i)) :
    ∀ i ∈ busySet e ∪ affected c,
      FixedAt k (t+1) (pins k t x (z.lanes e.waiting u.H e.activeSet t) c i) := by
  intro i hi'
  by_cases mem : i ∈ affected c
  · exact pinsFixed x mem hi (ready i mem)
  have inside := (mem_union.mp hi').resolve_right mem
  rw [pinsOff x mem]
  exact fixedTurn z hi e.pending inside (fixed i inside)

theorem sameTouched (busyEq : busy k x y b t = busy k x' y' b' t)
    (tr : atTime b t = atTime b' t) :
    touched k x y b t = touched k x' y' b' t := by
  have eq : singles b t = singles b' t := by
    ext i
    rw [singles_iff,singles_iff,tr]
  rw [touched,touched,busyEq,eq]

theorem sameActive (touch : touched k x y b t = touched k x' y' b' t)
    (site : (Event.path k x).site (t+1) = (Event.path k x').site (t+1))
    (fixed : ∀ i ∈ touched k x y b t, FixedAt k (t+1) (H i))
    (hy : history H y) (hy' : history H y') :
    active k x y b (t+1) = active k x' y' b' (t+1) := by
  ext i
  rw [active_next,active_next,←touch]
  by_cases mem : i ∈ touched k x y b t
  · rw [central,central,(fixed i mem).same _ _ (hy i) (hy' i),site]
  simp [mem]

#print axioms nextFixed
#print axioms sameTouched
#print axioms sameActive
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
