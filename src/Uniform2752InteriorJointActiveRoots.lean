import Uniform2752InteriorJointRootWindow

/-! JointActiveRoots2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates RootElim
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
variable {ι : Type} [Fintype ι] {L : Layout ι} {U : Finset Slot}
    {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {v : List (List ℕ)} {p q : ι → ℚ}

def extendFees (L : Layout ι) (U : Finset Slot) (p : ι → ℚ) (H : Slot → ℚ) (t : Slot) :=
  if t ∈ U then H t else ∑ m ∈ L.model.Mon t, L.coeff t m * ∏ s ∈ m, p s / 2048

theorem activeHyp (H : Slot → ℚ) (pos : ∀ x, 0 ≤ p x)
    (dummy : ∀ t ∉ U, ∀ x ∈ L.model.sitesOf t, L.donor x = 1)
    (sel : ∀ t ∈ U, ∀ J ⊆ L.model.sitesOf t,
      ∑ m ∈ (L.model.Mon t).filter (fun m => J ⊆ m), L.coeff t m * ∏ s ∈ m, p s / 2048 ≤
        H t * ∏ x ∈ J, L.donor x) :
    L.model.Hyp (L.extendFees U p H) p := by
  apply L.hyp
  intro t J sub
  unfold extendFees
  split
  · exact sel t (by assumption) J sub
  · rename_i out
    rw [prod_eq_one (fun x hx => dummy t out x (sub hx)),mul_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
      mul_nonneg (L.coeff0 t m) (prod_nonneg fun x _ => div_nonneg (pos x) (by norm_num))

theorem activeDiscount (h : Cert K P I v) (first : L.first.val = I.j) (off : L.first ∉ U)
    (f : Slot → Fin 8) (hu : 0 < K.u) (hc : 0 < K.cost) (n : Slot → ℕ) (d : ι → ℕ)
    (empty : ∀ t ∈ U, ∅ ∈ L.model.Mon t → L.model.κ t ∅ = 0)
    (cost : ∀ t ∈ U, ∀ y, L.model.root y = some t →
      p y ≤ (site K I (v.take t.val) (L.atSite y).role.date (t.val/4) (f t).val false : ℚ)/K.u)
    (cut : ∀ t ∈ U, ∀ y, L.model.root y = some t → n t ≤ d y ∧ q y ≤ max (p y - d y) 0) :
    ∀ t, L.model.Discount
      (L.extendFees U p (fun i => ((readSlot K P I i (f i)).fee : ℚ)/K.cost))
      (L.extendFees U p (fun i => ((readSlot K P I i (f i)).excluding K.u (n i) : ℚ)/K.cost))
      p q t := by
  intro t
  by_cases hit : t ∈ U
  · have ne : t ≠ L.first := by rintro rfl; contradiction
    refine rootDiscount h first ne (f t) hu hc (n t) _ _ p q d ?_ ?_
      (empty t hit) (cost t hit) (cut t hit)
    all_goals simp only [extendFees,if_pos hit,le_refl]
  · left
    simp only [extendFees,if_neg hit,le_refl]

theorem activeProduct (H : Slot → ℚ) (A : Finset Slot) (sub : A ⊆ U) :
    (∏ t ∈ A, L.extendFees U p H t) = ∏ t ∈ A, H t :=
  prod_congr rfl fun _ ht => if_pos (sub ht)

#print axioms activeHyp
#print axioms activeDiscount
#print axioms activeProduct
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
