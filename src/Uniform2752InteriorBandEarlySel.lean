import Uniform2752InteriorBandOrdinarySel
import Uniform2752InteriorBandPairRate
import Uniform2752InteriorBandBasicRate

/-! Singleton selection before the first marker root. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem live_next {K : Consts} {I : Inputs} (h : Positive K I)
    (sel : List (List ℕ)) (t b f : ℕ) (x : site K I sel t b f false ≠ 0) :
    site K I sel (t+1) b f false ≠ 0 := by
  rw [h.live] at x ⊢
  rw [pow_succ,← Nat.mul_assoc]
  omega

variable {ι : Type} [Fintype ι] (L : Layout ι)

theorem early_sel {t : Slot} (diff : t ≠ L.first)
    {D O : ι} (distinct : D ≠ O)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (empty : L.markers t = ∅)
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    {K : Consts} (even : 2 * (K.alpha/2) = K.alpha)
    (ha : 0 < K.alpha) (hd : 0 < K.unit) (hc : 0 < K.cost)
    (x y : ℕ) (live : x ≠ 0 → y ≠ 0)
    (cd : L.cost t P {D} ≤ (x : ℚ) / K.unit)
    (co : L.cost t P {O} ≤ (y : ℚ) / K.unit)
    (ad : (((firstTwo K [x,y]).1.getD 0 0 : ℕ) : ℚ) / K.alpha ≤ L.donor D)
    (ao : (((firstTwo K [x,y]).1.getD 1 0 : ℕ) : ℚ) / K.alpha ≤ L.donor O)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      ((firstTwo K [x,y]).2.1 : ℚ) / K.cost * ∏ z ∈ J, L.donor z := by
  obtain ⟨plain,direct,outer⟩ := first_price K even ha hd hc x y live
  have h0 : 0 ≤ ((firstTwo K [x,y]).2.1 : ℚ) / K.cost := by positivity
  refine L.ordinary_sel diff (S := ∅) distinct (by simp) (by simp) d o (by simp [empty])
    P pos _ 0 h0 ?_ ?_ ?_ (by simp [empty]) ?_ J
  · rw [add_zero]
    exact (add_le_add cd co).trans plain
  · exact cd.trans (direct.trans (mul_le_mul_of_nonneg_left ad h0))
  · exact co.trans (outer.trans (mul_le_mul_of_nonneg_left ao h0))
  intro A h ne
  exact (not_nonempty_empty (ne.mono h)).elim

#print axioms early_sel
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
