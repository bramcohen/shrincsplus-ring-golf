import Uniform2752InteriorBandHeads

/-! A monomial with distinct positions pays the falling product once,
even when several of its sites supply outgoing edges. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

def falling (r B : ℚ) (n : ℕ) := (∏ i ∈ range n, max (r - i) 0) / B ^ n

variable {rank : ι → ℕ} {r B : ℚ} {b : ι → ℚ}

omit [Fintype ι] in
theorem falling_bound (m : Finset ι) (B0 : 0 < B)
    (number : Set.BijOn rank m (range m.card))
    (b0 : ∀ s, 0 ≤ b s) (cap : ∀ s ∈ m, b s ≤ max (r - rank s) 0) :
    ∏ s ∈ m, b s / B ≤ falling r B m.card := by
  unfold falling
  rw [prod_div_distrib,prod_const]
  apply div_le_div_of_nonneg_right _ (pow_nonneg B0.le _)
  refine (prod_le_prod (fun s _ => b0 s) cap).trans (le_of_eq ?_)
  exact prod_bij (fun s _ => rank s) (fun _ hs => number.1 hs)
    (fun _ hs _ ht e => number.2.1 hs ht e) (fun _ hi => by
      obtain ⟨s,hs,e⟩ := number.2.2 hi
      exact ⟨s,hs,e⟩)
    (fun _ _ => rfl)

theorem of_ranked (h : M.Hyp H P) {N : Finset ι} {C : Finset (Conf ι)}
    {direct : ι → ℚ} {fee : ℚ} (b0 : ∀ s, 0 ≤ b s)
    (number : ∀ cv ∈ C, Set.BijOn rank cv.1 (range cv.1.card))
    (cap : ∀ cv ∈ C, ∀ s ∈ cv.1, b s ≤ max (r - rank s) 0)
    (pay : ∀ K ⊆ N, ∑ cv ∈ C with heads N cv = K,
      M.κ v cv.1 * falling r M.B cv.1.card * ∏ y ∈ K, M.edge (cv.2 y) y ≤
      fee * ∏ y ∈ K, direct y / M.B) : M.HeadBound v N C b direct fee := by
  intro K hK
  refine le_trans (sum_le_sum fun cv hc => ?_) (pay K hK)
  have e := (mem_filter.mp hc).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (falling_bound cv.1 h.B0 (number cv e) b0 (cap cv e)) (h.κ0 _ _))
    (prod_nonneg fun y _ => edge_nonneg h _ y)

#print axioms of_ranked
#print axioms falling_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
