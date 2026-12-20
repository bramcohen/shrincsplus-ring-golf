import Uniform2754HighSourceOrderedEventOrdRankMixCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)

def meanFactor (z : ℚ) (r : RankRow α) : ℚ :=
  meanTerm k a p S r false + z * meanTerm k a p S r true

theorem meanFactor_eq (z : ℚ) (r : RankRow α) :
    meanFactor k a p S z r =
      ∑ u, r.mass u * probeValue k a (r.choice u).pattern p S z 4 (r.choice u).companion := by
  simp only [meanFactor,meanTerm,term,coeff_eq,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  ring

theorem mean_product (rs : List (RankRow α)) (z : ℚ) :
    (∑ n ∈ range (rs.length+1), meanCounts k a p S rs n * z^n) =
      (rs.map (meanFactor k a p S z)).prod := by
  have hv : ∀ (xs : List (RankRow α)) (n : ℕ), xs.length < n →
      meanCounts k a p S xs n = 0 := by
    intro xs n hn
    induction xs generalizing n with
    | nil => simp [meanCounts,show n ≠ 0 by omega]
    | cons r xs ih =>
      rw [List.length_cons] at hn
      rw [meanCounts,if_neg (by omega),ih n (by omega),ih (n-1) (by omega)]
      ring
  induction rs with
  | nil => simp [meanCounts]
  | cons r rs ih =>
    rw [List.length_cons,List.map_cons,List.prod_cons,meanFactor]
    simp only [meanCounts,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    rw [shift_sum,sum_range_succ (f := fun n => meanCounts k a p S rs n * z^n),
      hv rs _ (Nat.lt_succ_self _),ih]
    ring

/-- Independent rows of one law per starting status. -/
theorem mean_powers (c b : RankRow α) (m n : ℕ) (z : ℚ) :
    let rs := List.replicate m c ++ List.replicate n b
    (∑ j ∈ range (rs.length+1), meanCounts k a p S rs j * z^j) =
      meanFactor k a p S z c ^ m * meanFactor k a p S z b ^ n := by
  simp only [mean_product,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate]

#print axioms mean_powers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
