import Uniform2754IncompleteD1UniformStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def activeFloor (i : ℕ) (v : Move) :=
  i ≤ v.center ∧ (v.check = .join → i+1 ≤ v.center)

theorem activationFloor {r : Row} {t i next w : ℕ} {s : State} {a : Bool} {v : Move}
    (le : i ≤ next) (mem : v ∈ activate r t s i next w a) : activeFloor i v := by
  unfold activate at mem
  dsimp only at mem
  by_cases empty : s.slots r a = 0
  · rw [if_pos empty] at mem
    contradiction
  rw [if_neg empty,List.mem_append] at mem
  generalize (if t < r.start then t else t - r.start) = age at mem
  rcases mem with direct | pair
  · split at direct
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
      rcases direct with rfl|rfl|rfl <;> simp [activeFloor,le]
      omega
    contradiction
  split at pair
  · obtain ⟨c,_,h⟩ := List.mem_flatMap.mp pair
    split at h
    · rw [List.mem_singleton] at h
      subst v
      simp [activeFloor,le]
    contradiction
  contradiction

theorem uniformFloor {r : Row} {t i : ℕ} {s : State} {v : Move} (early : t ≠ r.last)
    (mem : v ∈ uniformMoves r t s i) : activeFloor i v := by
  obtain ⟨mode,_,move⟩ := List.mem_flatMap.mp mem
  unfold moves at move
  dsimp only at move
  rw [beq_eq_false_iff_ne.mpr early,if_neg (by decide : ¬false = true)] at move
  rcases List.mem_append.mp move with idle|active
  · split at idle
    · rw [List.mem_singleton] at idle
      subst v
      unfold activeFloor
      dsimp only
      split <;> simp
    contradiction
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp active
  exact activationFloor (by omega) h

#print axioms uniformFloor
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
