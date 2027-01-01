import HeavyCloseCounts2752
import Uniform2754IncompleteD1MaskStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily

def mult (n h i : ℕ) :=
  if h ≤ i ∧ i ≤ h+n then choose n (i-h) else 0

theorem shift {n h k : ℕ} (hk : h+n ≤ k) (f : ℕ → ℚ) :
    binomial n (fun j => f (j+h)) =
      ((List.range (k+1)).map fun i => (mult n h i : ℚ) * f i).sum := by
  have eq : (List.range (k+1)).toFinset = range (k+1) := by ext; simp
  rw [binomial,← List.sum_toFinset _ List.nodup_range,eq]
  trans ∑ i ∈ (range (k+1)).filter (fun i => h ≤ i ∧ i ≤ h+n),
    (n.choose (i-h) : ℚ) * f i
  · refine sum_bij (fun j _ => j+h) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mem_range] at hj
      simp only [mem_filter,mem_range]
      omega
    · intro j _ l _ e
      exact Nat.add_right_cancel e
    · intro i hi
      simp only [mem_filter,mem_range] at hi
      exact ⟨i-h,mem_range.mpr (by omega),by omega⟩
    · intro j _
      simp
  · rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold mult
    split <;> simp [*,choose_eq]

#print axioms shift
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
