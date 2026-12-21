import Uniform2754IncompleteD1SingleChild

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x : Ticket}
variable {y : Fin n → Ticket} {b : Trace n j} {c : Choice n}
variable {H : Conditions n} {i : Fin n}

theorem pinsOff (x : Ticket) (off : i ∉ affected c) : pins k t x H c i = H i := by
  cases c with
  | idle => rfl
  | single l v f =>
    simp only [affected,mem_singleton] at off
    simp only [pins,directLanes,replaceLane,if_neg off]
  | pair l o =>
    simp only [affected,mem_insert,mem_singleton,not_or] at off
    simp only [pins,doubleLanes,replaceLane,if_neg off.1,if_neg off.2]

theorem pinsFixed (x : Ticket) (mem : i ∈ affected c) (hi : t < 46) (ready : Exposed k t (H i)) :
    FixedAt k (t+1) (pins k t x H c i) := by
  cases c with
  | idle => simp [affected] at mem
  | single l v f =>
    have eq : i = l := mem_singleton.mp mem
    subst l
    rw [pins,directLanes,replaceLane,if_pos rfl]
    exact FixedAt.direct ready hi _ _
  | pair l o =>
    have expose := ready.later (Nat.le_succ _)
    simp only [affected,mem_insert,mem_singleton] at mem
    rw [pins,doubleLanes,replaceLane]
    by_cases eq : i = o
    · subst o
      rw [if_pos rfl]
      exact FixedAt.pinSite hi expose _
    have il := mem.resolve_right eq
    subst l
    rw [if_neg eq,replaceLane,if_pos rfl]
    exact FixedAt.pinSite hi expose _

theorem eventLanes (m : matchesChoice k t x y b c) :
    busy k x y b (t+1) ∪ touched k x y b t = busy k x y b t ∪ affected c := by
  rw [observation_cover]
  cases c with
  | idle => rw [uses_idle m]; rfl
  | single l v f => rw [uses_single m.1]; rfl
  | pair l o =>
    obtain ⟨p,h,rfl,rfl⟩ := m
    rw [(uses_pair h).1]
    congr 1
    ext i
    cases Event.turn x t <;> simp [affected,or_comm]

#print axioms pinsFixed
#print axioms pinsOff
#print axioms eventLanes
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
