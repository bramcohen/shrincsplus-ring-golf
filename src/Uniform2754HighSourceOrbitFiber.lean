import Uniform2754HighSourceOrbitFraction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

theorem byFibers {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [Nonempty O]
    (count hits : I → ℕ) (reorder : O → I)
    (size : ∀ o, count (reorder o) ≤ Fintype.card O)
    (pos : ∀ i,0 < count i)
    (copies : ∀ i,(univ.filter (fun o => reorder o=i)).card ≤ hits i) :
    1 ≤ ∑ i,(hits i:ℚ)/count i := by
  have T : ∑ _ : O,(1:ℚ)/(Fintype.card O)=1 := by
    simp [div_eq_mul_inv,show (Fintype.card O:ℚ) ≠ 0 by positivity]
  rw [←T,←sum_fiberwise_of_maps_to (fun o (_ : o ∈ (univ : Finset O)) => mem_univ (reorder o))]
  apply sum_le_sum
  intro i _
  have sz (o : O) (m : o∈univ.filter (fun o => reorder o=i)) :
      (1:ℚ)/Fintype.card O ≤ 1/count i := by
    rw [←(mem_filter.mp m).2]
    exact one_div_le_one_div_of_le (by exact_mod_cast pos (reorder o)) (by exact_mod_cast size o)
  refine le_trans (sum_le_sum sz) ?_
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast copies i) (by positivity)
#print axioms byFibers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
