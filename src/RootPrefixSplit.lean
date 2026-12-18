import HighPhysical
import PrefixFold
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open _root_.Short2755.Primary.Grid.Join.Measure
open Distinct ShrincsGolfCandidate.CodeW HighTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 14000

theorem splitPayment (k : Fin 3) (p : ℚ) (hp : p ≤ rate Zm k) (n : ℕ) :
    scale*p*hits (full k) n [] ≤ pay id k n + scale*p*hits (HighTail.excess k) n [] := by
  have sp := scale_pos
  by_cases h : n ≤ 28
  · by_cases nz : 0 < n
    · rw [pay,if_pos ⟨nz,h⟩,Physical.iid,HighTail.small k n [] (by simp;omega)]
      rw [mul_zero,add_zero,←umean_mul_left]
      apply umean_mono
      intro B
      have e : {x | x ∈ (List.ofFn B).reverse ++ []} = Set.range B := by
        ext a
        simp [List.mem_ofFn,Set.mem_range]
      unfold full
      rw [e,←umean_mul_left]
      apply umean_mono
      intro t
      simp only [id_eq,RootPrice.score]
      split
      · rw [mul_one]
        exact mul_le_mul_of_nonneg_left hp sp.le
      · simp
    · obtain rfl : n = 0 := by omega
      rw [hits,hits,empty]
      simp [pay,HighTail.excess]
  · rw [pay,if_neg (by omega),zero_add,Physical.iid,Physical.iid]
    apply le_of_eq
    congr 1
    apply umean_congr
    intro B
    rw [HighTail.excess,if_neg (by simp;omega)]
    rfl

theorem priceAt (a : Bad) (j : P) (n i : ℕ) :
    scale * (draw a).wt j * single ((draw a).wt j) (fun d => hits (full (cls j)) d []) n i ≤
    single ((draw a).wt j) (if j ∈ live a then pay id (cls j) else fun _ => 0) n i +
    scale * (draw a).wt j * single ((draw a).wt j) (fun d => hits (HighTail.excess (cls j)) d []) n i := by
  by_cases h : j ∈ live a
  · have eq : (draw a).wt j = rate (weight a) (cls j) := if_pos h
    rw [if_pos h]
    have l : (Zm:ℚ) ≤ weight a := by exact_mod_cast (liveMass a).1
    have u : (draw a).wt j ≤ rate Zm (cls j) := by
      rw [eq]
      exact div_le_div_of_nonneg_left (by positivity) (by decide +kernel) l
    have b : 0 ≤ 1-(draw a).wt j := sub_nonneg.mpr (u.trans (by
      have : ∀ k : Fin 3, rate Zm k ≤ 1 := by decide +kernel
      exact this _))
    induction n generalizing i with
    | zero => exact splitPayment (cls j) _ u i
    | succ n ih =>
      simp only [single]
      linarith only [mul_le_mul_of_nonneg_left (ih i) b,
        mul_le_mul_of_nonneg_left (ih (i+1)) ((draw a).pos j)]
  · have eq : (draw a).wt j = 0 := if_neg h
    rw [if_neg h,Distinct.empty,eq]
    simp
#print axioms priceAt
end
end Short2755.Primary.RootGame.PrefixMean
