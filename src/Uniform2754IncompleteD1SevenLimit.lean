import Uniform2754IncompleteD1SevenKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem youngAdded {r : Row} {t i : ℕ} {s : State} {v : Move}
    (mem : v ∈ youngMoves r t s i) : v.added ≤ 2 := by
  obtain ⟨mode,_,move⟩ := List.mem_flatMap.mp mem
  simp only [youngMode] at move
  have drawBound (next w : ℕ) (right : v ∈ youngDraw r t s i next w) : v.added ≤ 2 := by
    simp only [youngDraw,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at right
    rcases right with (rfl|rfl|rfl) | pair
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    split at pair
    · rw [List.mem_singleton] at pair
      subst v
      exact le_rfl
    contradiction
  split at move
  · split at move
    · rw [List.mem_singleton] at move
      subst v
      exact Nat.zero_le _
    contradiction
  rcases List.mem_append.mp move with idle|fresh
  · split at idle
    · rw [List.mem_singleton] at idle
      subst v
      exact Nat.zero_le _
    contradiction
  exact drawBound _ _ fresh

theorem youngLimit {g : State → ℕ → ℕ} {n : ℕ}
    (stop : ∀ s a, n < a → g s a = 0) (r : Row) (t : ℕ) (s : State) (a : ℕ)
    (ha : n+2 < a) : youngStep r t g s a = 0 := by
  unfold youngStep
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  apply mul_eq_zero.mpr
  right
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hw
  have le := youngAdded mem
  simp [youngTerm,stop (youngRoute t s (quietMarks s m) v) _ (by omega : n < a-v.added)]

theorem sevenLimit (r : Row) (s : State) (a : ℕ) (ha : 4 < a) :
    sevenKernel r s a = 0 := by
  have endAt : ∀ m i, 0 < i → sevenEnd r m i = 0 := by
    intro m i hi
    simp [sevenEnd,hi.ne']
  exact youngLimit (youngLimit endAt r 6) r 5 s a ha

#print axioms sevenLimit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
