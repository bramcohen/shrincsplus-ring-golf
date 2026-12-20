import Uniform2754HighSourceOrderedEventOrdRankMixRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α]

theorem mix_left (rs : List (RankRow α)) (c : ℚ) (F : List Helper → ℚ) :
    mix rs (fun xs => c * F xs) = c * mix rs F := by
  simp_rw [mul_comm c]
  exact mix_scale rs F c

theorem mix_zero (rs : List (RankRow α)) : mix rs (fun _ => 0) = 0 := by
  simpa using mix_scale rs (fun _ => 0) 0

variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

def meanTerm (r : RankRow α) (b : Bool) : ℚ :=
  ∑ u, r.mass u * term k a p S (r.choice u) b

/-- Two coefficients per row suffice for every end count. -/
def meanCounts : List (RankRow α) → ℕ → ℚ
  | [], n => if n = 0 then 1 else 0
  | r :: rs, n =>
    meanTerm k a p S r false * meanCounts rs n +
      meanTerm k a p S r true * (if n = 0 then 0 else meanCounts rs (n-1))

theorem mix_counts (rs : List (RankRow α)) (n : ℕ) :
    mix rs (fun xs => counts k a p S xs n) = meanCounts k a p S rs n := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    rw [mix,meanCounts]
    by_cases h : n = 0 <;>
      simp only [counts,h,ite_true,ite_false,mix_add,mix_left,mix_zero,ih,
        meanTerm,mul_add,sum_add_distrib,sum_mul,mul_assoc]

#print axioms mix_counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
