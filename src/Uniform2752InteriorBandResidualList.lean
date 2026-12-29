import Uniform2752InteriorBandEmbeddings
import Uniform2752InteriorBandSmallColumn

/-! A family of ordered marker lists with a donor set for each list.
The destination enumeration is shared across the whole family. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P a : ι → ℚ} {k l : ℕ} {K : Finset ι}

theorem residual_le (h : M.Hyp H P) (a1 : ∀ i, 1 ≤ a i)
    (u : Fin l ≃ K) (m : Finset ι) (v : m ↪ Fin k)
    (edge : Fin l → Fin k → ℚ) (e0 : ∀ i x, 0 ≤ edge i x)
    (cap : ∀ i (j : m), M.reduced a (u i) (some j.val) ≤ edge i (v j)) :
    M.residual a m K ≤ ∑ e : Fin l ↪ Fin k, ∏ i, edge i (e i) := by
  let b : Fin m.card ≃ m := (Fintype.equivFinOfCardEq (Fintype.card_coe m)).symm
  let f := fun e : Fin l ↪ Fin m.card => (e.trans b.toEmbedding).trans v
  have inj : Function.Injective f := by
    intro x y eq
    exact Function.Embedding.ext fun i => b.injective (v.injective
      (congrArg (fun e : Fin l ↪ Fin k => e i) eq))
  rw [Model.residual_eq M a u b]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
    (fun e _ _ => prod_nonneg fun i _ => e0 i (e i)))
  rw [sum_image inj.injOn]
  exact sum_le_sum fun e _ => prod_le_prod (fun _ _ => Model.reduced_nonneg h a1 _ _)
    fun i _ => cap i (b (e i))

theorem residual_bound (h : M.Hyp H P) (a1 : ∀ i, 1 ≤ a i)
    (G : Finset ℤ) (u : Fin l ≃ K) (d : ι → ℚ) (d0 : ∀ y, 0 ≤ d y)
    (edge : Fin l → Marker → ℚ) (e0 : ∀ i x, 0 ≤ edge i x)
    (cap : ∀ i b, ∑ j, edge i (b,j) ≤ factor b * d (u i))
    (F : Finset (Fin k → Marker)) (m : (Fin k → Marker) → Finset ι)
    (real : ∀ p ∈ F, ∃ v : m p ↪ Fin k, ∀ i (j : m p),
      M.reduced a (u i) (some j.val) ≤ edge i (p (v j))) :
    (∑ p ∈ F, (∏ j, weight G (p j)) * M.residual a (m p) K) ≤
      (k.descFactorial l : ℚ) * ((3 * G.card : ℚ)^(k-l) * ((3 * 1024)^l * ∏ y ∈ K, d y)) := by
  have eq : ∏ i, d (u i) = ∏ y ∈ K, d y := by
    rw [← prod_attach K]
    exact Fintype.prod_equiv u _ (fun y : K => d y) (fun _ => rfl)
  rw [← eq]
  refine le_trans ?_ (list_bound G edge e0 (fun i => d (u i)) (fun i => d0 _) cap F)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨v,hv⟩ := real p hp
  simp only [cost,← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (residual_le h a1 u (m p) v (fun i j => edge i (p j)) (fun i j => e0 i _) hv)
    (prod_nonneg fun j _ => weight_nonneg G _)

#print axioms residual_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
