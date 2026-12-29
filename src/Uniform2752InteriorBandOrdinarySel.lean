import Uniform2752InteriorBandLayout
import Uniform2752InteriorBandOrdinary

/-! Selection inequality outside the first slot. The marker family
may be empty, in particular for earlier slots. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Sieve.Later
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι] (L : Layout ι)

def cost (t : Slot) (P : ι → ℚ) (m : Finset ι) :=
  L.coeff t m * ∏ s ∈ m, P s / 2048

theorem ordinary_sel {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (pool : ∀ m ∈ L.markers t, m ⊆ S)
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x) (H V : ℚ) (h0 : 0 ≤ H)
    (plain : L.cost t P {D} + L.cost t P {O} + V ≤ H)
    (direct : L.cost t P {D} ≤ H * L.donor D)
    (outer : L.cost t P {O} ≤ H * L.donor O)
    (base : ∑ m ∈ L.markers t, L.cost t P m ≤ V)
    (marked : ∀ J ⊆ S, J.Nonempty →
      ∑ m ∈ (L.markers t).filter (fun m => J ⊆ m), L.cost t P m ≤ H * ∏ x ∈ J, L.donor x)
    (J : Finset ι) :
    ∑ m ∈ (L.model.Mon t).filter (fun m => J ⊆ m), L.coeff t m * ∏ s ∈ m, P s / 2048 ≤
      H * ∏ x ∈ J, L.donor x := by
  refine ordinary distinct hd ho ?_ pool (w := L.cost t P) ?_ L.donor0 h0
    ((add_le_add le_rfl base).trans plain) direct outer marked J
  · intro m hm
    have h := L.member.mp hm
    rw [valid,if_neg diff] at h
    rcases h with ⟨x,rfl,h|h⟩|⟨_,mem,_⟩
    · exact Or.inl (congrArg singleton (d x h))
    · exact Or.inr (Or.inl (congrArg singleton (o x h)))
    exact Or.inr (Or.inr mem)
  intro m
  exact mul_nonneg (L.coeff0 t m) (prod_nonneg fun x _ => div_nonneg (pos x) (by norm_num))

#print axioms ordinary_sel
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
