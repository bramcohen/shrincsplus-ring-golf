import Uniform2754OrdinaryHistoryArrival
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {H X : Type} {s : Finset H} {k : ℕ} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status}

def excess (s : Finset H) (k : ℕ) (f : H → ℚ) :=
  ∑ A ∈ s.powerset.filter (fun A => k ≤ A.card), ∏ j ∈ A, f j

theorem geometric {z : ℚ} (hz : 1 ≤ z) {f : H → ℚ} (nn : ∀ j,0 ≤ f j) :
    excess s k f ≤ (∏ j ∈ s,(1+z*f j))/z^k := by
  have pos : 0 < z := by linarith
  rw [le_div_iff₀ (by positivity),mul_comm, excess,mul_sum,prod_one_add]
  refine le_trans (b:=∑ A ∈ s.powerset.filter (fun A => k ≤ A.card),∏ j ∈ A,z*f j)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro A hA
    rw [prod_mul_distrib,prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (mem_filter.mp hA).2)
      (prod_nonneg fun j _ => nn j)
  intro A _ _
  exact prod_nonneg (fun j _ => mul_nonneg pos.le (nn j))

theorem menuPositive (g : Status) (u b : ℕ) (m : Run → Bool) :
    0 ≤ mass g u b m := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  exact costPos ..

theorem excess28 {z : ℚ} (hz : 1 ≤ z) (hs : s.card ≤ 28) (hu : Width u)
    (old : ∀ j ∈ s,History p key w (Z j) b (M j) (g j)) (off : ∀ j ∈ s,(g j).live=false)
    (m : H → Run → Bool) :
    excess s k (fun j => mass (g j) u b (m j)) ≤ (1+z/32)^28/z^k := by
  have pos : 0 < z := by linarith
  apply (geometric hz (fun j => menuPositive (g j) u b (m j))).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (b:=∏ _j ∈ s, (1+z/32)) (prod_le_prod ?_ ?_)
  · rw [prod_const]
    exact pow_le_pow_right₀ (by linarith) hs
  · intro j _
    have := menuPositive (g j) u b (m j)
    positivity
  intro j hj
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (massSmall hu (old j hj) (off j hj) (m j)) pos.le).trans (by ring_nf;exact le_rfl))

theorem sixteen (hs : s.card ≤ 28) (hu : Width u)
    (old : ∀ j ∈ s,History p key w (Z j) b (M j) (g j)) (off : ∀ j ∈ s,(g j).live=false)
    (m : H → Run → Bool) :
    excess s 16 (fun j => mass (g j) u b (m j)) ≤ 2 / (10:ℚ)^16 :=
  (excess28 (k:=16) (z:=43) (by norm_num) hs hu old off m).trans (by norm_num)

theorem twentyFour (hs : s.card ≤ 28) (hu : Width u)
    (old : ∀ j ∈ s,History p key w (Z j) b (M j) (g j)) (off : ∀ j ∈ s,(g j).live=false)
    (m : H → Run → Bool) :
    excess s 24 (fun j => mass (g j) u b (m j)) ≤ 8 / (10:ℚ)^32 :=
  (excess28 (k:=24) (z:=192) (by norm_num) hs hu old off m).trans (by norm_num)

#print axioms geometric
#print axioms excess28
#print axioms sixteen
#print axioms twentyFour
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
