import Uniform2752InteriorBandOrdered
import Uniform2752InteriorBandSmallPhysical

/-! Pointwise cover by occupied marker lists. Injectivity of the
list encoding on the occupied lists prevents double counting. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} {G : Finset ℤ} {k : ℕ} {S : Finset Marker} {denom : ℚ}

theorem cover (pos : 0 < denom) (bound : denom ≤ ordSum (weight G) k S)
    (mon : (Fin k → Marker) → Finset ι) (M : Finset (Finset ι))
    (inj : Set.InjOn mon (↑(supported k S) : Set (Fin k → Marker)))
    (mem : ∀ p ∈ supported k S, mon p ∈ M)
    (cost : Finset ι → ℚ) (c0 : ∀ m ∈ M, 0 ≤ cost m)
    (pay : ∀ p ∈ supported k S, (∏ j, weight G (p j)) / denom ≤ cost (mon p)) :
    1 ≤ ∑ m ∈ M, cost m := by
  have sub : (supported k S).image mon ⊆ M := image_subset_iff.mpr mem
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun m hm _ => c0 m hm))
  rw [sum_image inj]
  refine le_trans ?_ (sum_le_sum pay)
  rw [← sum_div,supported_sum,le_div_iff₀ pos,one_mul]
  exact bound

def denominator (c k : ℕ) := ∏ d ∈ range k, ((c : ℚ) - 8*d)

theorem denominator_pos {c : ℕ} (legal : k = 0 ∨ 8 * (k-1) < c) :
    0 < denominator c k := by
  refine prod_pos fun d hd => sub_pos.mpr ?_
  have le := mem_range.mp hd
  exact_mod_cast (show 8 * d < c by omega)

variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {A : Finset Arc}

theorem physical_cover (j : ℕ) (hj : j ≤ 27)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K : ℕ → ℕ) (known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known p s).card ≤ K s)
    (eq : covered A = covered (pool f p (j+1))) (c : ℕ)
    (budget : c ≤ demand K (Fintype.card H) (fun h => (resid h (gaps A)).card) -
      4 * eta (gaps A))
    (legal : k = 0 ∨ 8 * (k-1) < c)
    (mon : (Fin k → Marker) → Finset ι) (M : Finset (Finset ι))
    (inj : Set.InjOn mon (↑(supported k (occupied f p (j+1))) : Set (Fin k → Marker)))
    (mem : ∀ q ∈ supported k (occupied f p (j+1)), mon q ∈ M)
    (cost : Finset ι → ℚ) (c0 : ∀ m ∈ M, 0 ≤ cost m)
    (pay : ∀ q ∈ supported k (occupied f p (j+1)),
      (∏ i, weight (gaps A) (q i)) / denominator c k ≤ cost (mon q)) :
    1 ≤ ∑ m ∈ M, cost m := by
  refine cover (denominator_pos legal)
    (demand_positive j hj joined unseen K known eq k c budget ?_) mon M inj mem cost c0 pay
  rcases legal with h | h
  · exact Or.inl h
  right
  have le : 8 * (k:ℚ) ≤ c + 8 := by exact_mod_cast (show 8 * k ≤ c+8 by omega)
  linarith

#print axioms physical_cover
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
