import Uniform2754IncompleteD1StrictMoves

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem activationCap {r : Row} {t i next w : ℕ} {s : State} {a : Bool} {v : Move}
    (mem : v ∈ activate r t s i next w a) : v.shift ≤ s.center+98 := by
  unfold activate at mem
  dsimp only at mem
  by_cases empty : s.slots r a = 0
  · rw [if_pos empty] at mem
    contradiction
  rw [if_neg empty,List.mem_append] at mem
  generalize (if t < r.start then t else t - r.start) = age at mem
  rcases mem with direct | pair
  · split at direct
    · have bit : (rebate r t s && !s.pending).toNat ≤ 1 := by
        cases (rebate r t s && !s.pending) <;> decide
      simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
      rcases direct with rfl|rfl|rfl <;> simp only <;> omega
    · contradiction
  · split at pair
    · obtain ⟨c,_,h⟩ := List.mem_flatMap.mp pair
      split at h
      · rw [List.mem_singleton] at h
        subst v
        exact le_rfl
      contradiction
    contradiction

theorem moveCap {r : Row} {t i base mode : ℕ} {s : State} {v : Move}
    (mem : v ∈ moves r t s i base mode) : v.shift ≤ s.center+98 := by
  unfold moves at mem
  dsimp only at mem
  split at mem
  · split at mem
    · rw [List.mem_singleton] at mem
      subst v
      change s.center+2 ≤ s.center+98
      omega
    contradiction
  rcases List.mem_append.mp mem with idle | direct
  · split at idle
    · rw [List.mem_singleton] at idle
      subst v
      change s.center+2 ≤ s.center+98
      omega
    contradiction
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp direct
  exact activationCap h

#print axioms moveCap
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
