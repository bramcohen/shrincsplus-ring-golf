import HeavyEarlyMatrix2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily

def indicator (i j : ℕ) : ℚ := if j = i then 1 else 0

theorem evaluate_indicator {k i n h : ℕ} (hi : i ≤ k) (hk : h+n ≤ k) :
    binomial n (fun j => indicator i (j+h)) = mult n h i := by
  have e : (List.range (k+1)).toFinset = range (k+1) := by ext; simp
  rw [shift hk,← List.sum_toFinset _ List.nodup_range,e,
    sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [indicator]
  intro j _ ne
  simp [indicator,ne]

theorem multiplicity {k i : ℕ} (hi : i ≤ k) (m : Marks) (hm : m.active.length ≤ k) :
    ((splitMarks m.active).map fun part =>
      mult (k-m.active.length) part.active.length i).sum = choose k i := by
  have e := splitBinomial m.active (k-m.active.length) (indicator i)
  rw [Nat.sub_add_cancel hm] at e
  have h : binomial k (indicator i) = (choose k i : ℚ) := by
    rw [binomial,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · simp [indicator,choose_eq]
    intro j _ ne
    simp [indicator,ne]
  apply Nat.cast_injective (R:=ℚ)
  have cast (xs : List ℕ) : (xs.sum : ℚ) = (xs.map fun n => (n : ℚ)).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih]
  rw [← h,← e,cast,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro part hp
  have len := partLength hp
  exact (evaluate_indicator hi (by omega : part.active.length + (k-m.active.length) ≤ k)).symm
#print axioms evaluate_indicator
#print axioms multiplicity
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
