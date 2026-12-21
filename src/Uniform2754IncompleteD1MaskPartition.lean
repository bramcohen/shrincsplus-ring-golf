import Uniform2754IncompleteD1MaskRoute
import Uniform2754IncompleteD1Pascal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem partLength {ms : List ℕ} {part : Marks} (hp : part ∈ splitMarks ms) :
    part.active.length ≤ ms.length := by
  induction ms generalizing part with
  | nil =>
    simp [splitMarks] at hp
    subst part
    simp
  | cons a ms ih =>
    rw [splitMarks,List.mem_flatMap] at hp
    obtain ⟨rest,hr,h⟩ := hp
    have le := ih hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only [List.length_cons] <;> omega

theorem groupParts (xs : List Marks) (n : ℕ) (g : Marks → ℚ)
    (size : ∀ x ∈ xs, x.active.length ≤ n) :
    (xs.map g).sum = ∑ h ∈ range (n+1),
      ((xs.filter (fun x => x.active.length == h)).map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le := size x (by simp)
    have eq (h : ℕ) :
        (((x::xs).filter (fun y => y.active.length == h)).map g).sum =
        (if x.active.length = h then g x else 0) +
          ((xs.filter (fun y => y.active.length == h)).map g).sum := by
      by_cases e : x.active.length = h <;> simp [e]
    rw [sum_congr rfl (fun h _ => eq h),sum_add_distrib,List.map_cons,List.sum_cons,
      ih (fun y hy => size y (List.mem_cons_of_mem _ hy))]
    simp [mem_range,Nat.lt_succ_of_le le]

theorem exchangeBinomial {α : Type} (xs : List α) (n : ℕ) (g : α → ℕ → ℚ) :
    (xs.map fun x => binomial n (g x)).sum =
      binomial n (fun j => (xs.map fun x => g x j).sum) := by
  induction xs with
  | nil => simp [binomial]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,binomial_add]

#print axioms groupParts
#print axioms exchangeBinomial
#print axioms partLength
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
