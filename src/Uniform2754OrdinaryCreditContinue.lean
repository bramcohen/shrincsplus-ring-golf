import Uniform2754OrdinaryExactDraw
import Uniform2754OrdinaryHistoryWitness
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [DecidableEq H]

/-- V records actual selections. In particular a score skipped by a split
    is not charged as if the contributor had been selected. -/
def continued (rule : ℕ → ℕ → Move) (f : H → ℕ) (F : Finset H → ℚ) :
    ℕ → ℕ → Finset H → ℕ → Finset H → ℚ
  | 0,_,_,_,V => F V
  | n+1,h,S,k,V =>
    if k=0 then F V else
    match rule h k with
    | .stop => F V
    | .draw =>
      let A := S.filter fun i => f i ≤ h
      ∑ i ∈ A, ((min (f i) k : ℕ):ℚ)/k *
        continued rule f F n h (A.erase i) (k-f i) (insert i V)
    | .split c =>
      if k ≤ c*h then
        ∑ U ∈ ((S.filter fun i => f i=h).powerset.filter fun U => U.card ≤ c),
          if k ≤ U.card*h then F (V ∪ U)
          else continued rule f F n (lower h) (S \ U) (k-U.card*h) (V ∪ U)
      else F V

theorem continueBound (rule : ℕ → ℕ → Move) (f : H → ℕ) (F : Finset H → ℚ)
    (paid : ∀ V, (∀ i ∈ V,0 < f i) → 1 ≤ F V)
    (n h : ℕ) (S : Finset H) (k : ℕ) (V : Finset H) (ok : ∀ i ∈ V,0 < f i) :
    exactCredit rule f n h S k ≤ continued rule f F n h S k V := by
  induction n generalizing h S k V with
  | zero => exact paid V ok
  | succ n ih =>
    rw [continued,exactCredit]
    by_cases z : k=0
    · simpa only [if_pos z] using paid V ok
    rw [if_neg z,if_neg z]
    cases rule h k with
    | stop => exact paid V ok
    | draw =>
      apply sum_le_sum
      intro i _
      by_cases a : f i=0
      · simp [a]
      refine mul_le_mul_of_nonneg_left (ih _ _ _ _ ?_) (by positivity)
      intro j hj
      rcases mem_insert.mp hj with rfl|m
      · omega
      exact ok j m
    | split c =>
      simp only
      split
      · rename_i cap
        apply sum_le_sum
        intro U hu
        have good : ∀ i ∈ V ∪ U,0 < f i := by
          intro i hi
          rcases mem_union.mp hi with x|x
          · exact ok i x
          have b := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hu).1 x)).2
          by_contra! ne
          have : h=0 := by omega
          simp [this,z] at cap
        split
        · exact paid _ good
        exact ih _ _ _ _ good
      exact paid V ok

#print axioms continueBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
