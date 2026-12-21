import Uniform2754IncompleteD1CaseJoin
import Uniform2754IncompleteD1PinWeight

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket}
variable {b : Trace n j} {i o : Fin n} {H : Conditions n}

def pins (k : Fin 3) (t : ℕ) (x : Ticket) (H : Conditions n) : Choice n → Conditions n
  | .idle => H
  | .single l visit far => directLanes k x H l t visit far
  | .pair a d => doubleLanes k x H a d t

theorem pinsSub (c : Choice n) (h : history (pins k t x H c) y) : history H y := by
  intro l
  specialize h l
  cases c with
  | idle => exact h
  | single a visit far =>
    by_cases e : l = a
    · subst l
      rw [pins,directLanes,replaceLane,if_pos rfl] at h
      exact h.1.1
    simpa only [pins,directLanes,replaceLane,if_neg e] using h
  | pair a d =>
    rw [pins,doubleLanes] at h
    by_cases eq : l = d
    · subst l
      rw [replaceLane,if_pos rfl] at h
      exact h.1
    rw [replaceLane,if_neg eq] at h
    by_cases same : l = a
    · subst l
      rw [replaceLane,if_pos rfl] at h
      exact h.1
    simpa only [replaceLane,if_neg same] using h

theorem pairSites (legal : Legal k x y b)
    (pair : matchesChoice k t x y b (.pair i o)) :
    i ≠ o ∧ (Event.path k (y i)).site (t+1) =
      pairSite (Event.path k x) t (Event.turn x t) ∧
      (Event.path k (y o)).site (t+1) = pairSite (Event.path k x) t (!(Event.turn x t)) := by
  obtain ⟨p,h,rfl,rfl⟩ := pair
  have lt : t < j := by
    by_contra no
    simp [atTime,no] at h
  have e : b ⟨t,lt⟩ = some (.inr p) := by simpa [atTime,lt] using h
  have site (z) := (legal.double _ p e).2 z
  exact ⟨(pair_injective legal _ p e).ne (by cases Event.turn x t <;> decide),
    other_only (site _).1 (site _).2,other_only (site _).1 (site _).2⟩

theorem pinsHit (legal : Legal k x y b) (h : history H y)
    (c : Choice n) (m : matchesChoice k t x y b c) : history (pins k t x H c) y := by
  intro l
  cases c with
  | idle => exact h l
  | single a visit far =>
    rw [pins,directLanes,replaceLane]
    split
    · subst l
      exact ⟨⟨h _,m.2.1⟩,m.2.2.1⟩
    exact h _
  | pair a d =>
    obtain ⟨_,left,right⟩ := pairSites legal m
    rw [pins,doubleLanes]
    rw [replaceLane]
    split
    · subst l
      exact ⟨h _,right⟩
    rw [replaceLane]
    split
    · subst l
      exact ⟨h _,left⟩
    exact h _

#print axioms pinsHit
#print axioms pinsSub
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
