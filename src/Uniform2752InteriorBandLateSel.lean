import Uniform2752InteriorBandLateForest
import Uniform2752InteriorBandOrdinarySel

/-! Late roots cannot donate. Setting their donor allowances to
one lets the unrestricted sum pay every prescribed subset. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset EndTree
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem late_sel {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (pool : ∀ m ∈ L.markers t, m ⊆ S)
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x) (H : ℚ)
    (h b : ℕ) (p : ℚ) (p0 : 0 < p) (p1 : p ≤ 1)
    (k : Mark → ι) (inj : ∀ A ∈ forest h b, Set.InjOn k A)
    (fam : L.markers t = (forest h b).image (fun A => A.image k))
    (same : ∀ A ∈ L.markers t, L.coeff t A = 1)
    (cap : ∀ A ∈ forest h b, ∀ a ∈ A, P (k a) / 2048 ≤ p)
    (plain : L.cost t P {D} + L.cost t P {O} + fee h p ≤ H)
    (ad : L.donor D = 1) (ao : L.donor O = 1) (am : ∀ x ∈ S, L.donor x = 1)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      H * ∏ x ∈ J, L.donor x := by
  have nn (x : ι) : 0 ≤ P x / 2048 := div_nonneg (pos x) (by norm_num)
  have zero (A : Finset ι) : 0 ≤ L.cost t P A :=
    mul_nonneg (L.coeff0 t A) (prod_nonneg fun x _ => nn x)
  have base : ∑ A ∈ L.markers t, L.cost t P A ≤ fee h p := by
    refine le_trans (le_of_eq ?_) (relabel k (fun x => P x / 2048) p p0 p1 h b inj
      (fun A ha a h' => ⟨nn _,cap A ha a h'⟩) nn)
    rw [← fam]
    exact sum_congr rfl fun A ha => by rw [cost,same A ha,one_mul]
  have f0 := (sum_nonneg fun A (_ : A ∈ L.markers t) => zero A).trans base
  have dz := zero {D}
  have oz := zero {O}
  refine L.ordinary_sel diff distinct hd ho d o pool P pos H (fee h p)
    (by linarith) plain (by rw [ad]; linarith) (by rw [ao]; linarith) base ?_ J
  intro I sub _
  rw [prod_eq_one (fun x hx => am x (sub hx)),mul_one]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _ => zero A)).trans
    (base.trans (by linarith))

#print axioms late_sel
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
