import Uniform2752LargeFirstMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset
noncomputable section
set_option autoImplicit false
namespace Front

theorem sum_quote_le {X : Type} (D : Finset X) (P : X → Change → ℚ)
    (u : ℚ) (price : Change → ℚ) (d j : ℕ)
    (bound : ∀ c, (∑ x ∈ D, P x c) ≤ u * price c) :
    (∑ x ∈ D, quote (P x) d j) ≤ u * quote price d j := by
  simp only [quote_eq,sum_add_distrib]
  rw [sum_comm,mul_add,mul_sum]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound _) (by positivity)
  rw [← sum_div,sum_add_distrib,← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (bound _) (bound _)) (by positivity)

/-- Prices may vary across the routes of the same age. Only their sum
at each fixed change is charged to the corresponding front mass. -/
theorem by_age {X : Type} (D : Finset X) (age : X → ℕ) (P : X → Change → ℚ)
    (v : Front) (j : ℕ) (hj : j < 36) (price : Change → ℚ)
    (small : ∀ x ∈ D, age x ≤ 6)
    (zero : (∑ x ∈ D with age x = 0, P x .normal) ≤ v.zero * price .normal)
    (mass : ∀ z : Fin 6, ∀ c, (∑ x ∈ D with age x = z.val+1, P x c) ≤ v.mass z * price c) :
    (∑ x ∈ D, if age x = 0 then P x .normal else quote (P x) (age x) j) ≤
      v.normal * price .normal + total (v.free j) (fun t => price (.free t)) +
      total (v.force j) (fun t => price (.forced t)) := by
  have ok : ∀ x ∈ D, age x ∈ range 7 := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (small x hx))
  rw [mix_eq v j (by omega),← sum_fiberwise_of_maps_to ok,← Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_succ]
  apply add_le_add
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) zero
    intro x hx
    exact if_pos (mem_filter.mp hx).2
  refine sum_le_sum fun z _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_quote_le _ _ _ _ _ _ (mass z))
  intro x hx
  have eq : age x = z.val+1 := (mem_filter.mp hx).2
  rw [eq,if_neg (Nat.succ_ne_zero _)]

end Front
#print axioms Front.by_age
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
