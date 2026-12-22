import Uniform2754CompleteOccupancy

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset
set_option maxHeartbeats 1000000
variable {α : Type} [DecidableEq α]

def weight (level : α → ℕ) (T : Finset α) : ℚ :=
  reciprocal (T.sup level) * ∏ i ∈ T, excess (level i)

def coefficient (M : Finset α) (level : α → ℕ) (r : ℕ) : ℚ :=
  (if r = 0 then 1 else 0) +
    ∑ T ∈ marked M with T.card = r, weight level T

omit [DecidableEq α] in
theorem weight_nn (level : α → ℕ) (T : Finset α) : 0 ≤ weight level T :=
  mul_nonneg (div_nonneg zero_le_one (excess_nn _)) (prod_nonneg fun _ _ => excess_nn _)

omit [DecidableEq α] in
theorem coefficient_nn (M : Finset α) (level : α → ℕ) (r : ℕ) :
    0 ≤ coefficient M level r := by
  unfold coefficient
  exact add_nonneg (by split <;> norm_num) (sum_nonneg fun _ _ => weight_nn _ _)

/-- At each occupied set, use the one exemption available for that assignment.
If no excess is positive the uncorrected product is one. -/
theorem ownerProduct (S : Finset α) (level : α → ℕ) (P : ℚ)
    (plain : P ≤ ∏ i ∈ S, (1 + excess (level i)))
    (free : ∀ a ∈ S, P ≤ ∏ i ∈ S.erase a, (1 + excess (level i))) :
    P ≤ 1 + ∑ T ∈ marked S, weight level T := by
  by_cases pos : ∃ a ∈ S, 1 ≤ level a
  · obtain ⟨a,ha,h⟩ := pos
    obtain ⟨p,hp,top⟩ := exists_max_image S level ⟨a,ha⟩
    exact (free p hp).trans (omitMax S level p hp (h.trans (top a ha)) top)
  have z : ∀ i ∈ S, level i = 0 := by
    intro i hi
    have h : ¬ 1 ≤ level i := fun e => pos ⟨i,hi,e⟩
    omega
  rw [prod_eq_one (fun i hi => by simp [z i hi,excess])] at plain
  exact plain.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => weight_nn _ _))

/-- The physical comparison only needs to produce the occupied-set
bounds. The same degree rates serve all marked subsets. -/
theorem polynomial (U M : Finset α) (sub : M ⊆ U) (L : ℕ) (F : ℕ → ℚ)
    (nn : ∀ h ≤ U.card, 0 ≤ F h) (level : α → ℕ) (P : Finset α → ℚ)
    (plain : ∀ A ∈ U.powerset, P A ≤ ∏ i ∈ M ∩ A, (1 + excess (level i)))
    (free : ∀ A ∈ U.powerset, ∀ a ∈ M ∩ A,
      P A ≤ ∏ i ∈ (M ∩ A).erase a, (1 + excess (level i))) :
    ∑ A ∈ U.powerset, P A * (F A.card / (L : ℚ)^A.card) ≤
      ∑ r ∈ range (M.card+1), coefficient M level r * contraction U.card r L F := by
  refine le_trans ?_ (le_of_eq ((collect U M sub L F (weight level)).trans ?_))
  · refine sum_le_sum fun A ha => mul_le_mul_of_nonneg_right
      (ownerProduct _ _ _ (plain A ha) (free A ha)) ?_
    exact div_nonneg (nn _ (card_le_card (mem_powerset.mp ha))) (by positivity)
  have maps : ∀ T ∈ marked M, T.card ∈ range (M.card+1) := by
    intro T ht
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp ht).1)))
  rw [← sum_fiberwise_of_maps_to maps]
  simp only [coefficient,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun T ht => by rw [(mem_filter.mp ht).2]

#print axioms polynomial
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
