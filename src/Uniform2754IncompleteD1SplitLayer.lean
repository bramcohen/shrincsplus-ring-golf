import Uniform2754IncompleteD1SplitProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem sumSelections (A : Finset ℕ) (l : List Marks) (m : ℕ → ℕ) (g : ℕ → Marks → ℚ) :
    ∑ k ∈ A, (m k : ℚ) * (l.map (g k)).sum =
      (l.map fun x => ∑ k ∈ A, (m k : ℚ) * g k x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]

theorem splitLayer (r : Row) (t q : ℕ) (source s : ℕ → State) (m : ℕ → ℕ)
    (active : List ℕ)
    (reset : ∀ k ≤ q, m k ≠ 0 → (source k).reset r t = s k)
    (center : ∀ k ≤ q, m k ≠ 0 → (s k).center = k + active.length)
    (marks : ∀ k ≤ q, m k ≠ 0 → (s k).marks.active = active)
    (f : State → ℚ) :
    ∑ k ∈ range (q+1), (m k : ℚ) * step rankPrice r t f (source k) =
      ((splitMarks active).map fun split => ∑ k ∈ range (q+1),
        (m k : ℚ) * binomial k (afterThin rankPrice r t f (s k) split)).sum := by
  rw [←sumSelections _ _ m
    (fun k split => binomial k (afterThin rankPrice r t f (s k) split))]
  apply sum_congr rfl
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases h : m k = 0
  · simp [h]
  rw [splitStep r t f (s k) _ (reset k le h),marks k le h,center k le h,Nat.add_sub_cancel]

#print axioms splitLayer
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
