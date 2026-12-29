import Uniform2752InteriorBandLatePrice

/-! Cost of the late family including the single-endpoint rule
at height one. A relabeling need only be injective within a term. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Finset
open scoped Classical
set_option autoImplicit false

def forest (h b : ℕ) : Family := if h = 1 then {{(0,(b : ℤ))}} else tree 0 0 h

def fee (h : ℕ) (p : ℚ) := if h = 1 then p else value p h

theorem forest_bound (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (h b : ℕ) :
    bill p (forest h b) ≤ fee h p := by
  by_cases e : h = 1
  · simp [forest,e,fee,bill]
  simpa [forest,fee,e] using priced p pos small 0 0 h

theorem relabel {X : Type} (k : Mark → X) (P : X → ℚ) (p : ℚ)
    (pos : 0 < p) (small : p ≤ 1) (h b : ℕ)
    (inj : ∀ A ∈ forest h b, Set.InjOn k A)
    (pay : ∀ A ∈ forest h b, ∀ a ∈ A, 0 ≤ P (k a) ∧ P (k a) ≤ p)
    (nonneg : ∀ x, 0 ≤ P x) :
    ∑ A ∈ (forest h b).image (fun A => A.image k), ∏ x ∈ A, P x ≤ fee h p := by
  refine le_trans ?_ (forest_bound p pos small h b)
  refine le_trans (sum_image_le_of_nonneg (fun A _ => prod_nonneg fun x _ => nonneg x)) ?_
  apply sum_le_sum
  intro A ha
  rw [prod_image (inj A ha),← prod_const]
  exact prod_le_prod (fun a ha' => (pay A ha a ha').1) (fun a ha' => (pay A ha a ha').2)

#print axioms relabel
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
