import Uniform2752InteriorBandSurcharges
import Uniform2752InteriorBandLists

/-! The ordered-list coefficient is the product of cell weights
divided by the lower bound on the ordered polynomial. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

set_option maxHeartbeats 1200000

structure Batch (J : Finset ι) (x : ι → Arc) where
  fixed : Finset ι
  sub : fixed ⊆ J
  inj : Set.InjOn x (↑fixed : Set ι)
  k : ℕ
  G : Finset ℤ
  denom : ℚ
  pos : 0 < denom
  F : Finset (Fin k → Small.Marker)
  mon : (Fin k → Small.Marker) → Finset ι
  common : ∀ p ∈ F, mon p ∩ J = fixed
  coeff : ∀ p ∈ F, g.coeff g.first (mon p) = (∏ j, Small.weight G (p j)) / denom
  tail : ∀ p ∈ F, ∃ v : Fin k ≃ ↥(mon p \ J), ∀ i,
    Small.inside (p i) ∧ (g.request (v i)).role = .first g.first (Small.age (p i)) ∧
      (g.request (v i)).coord = (p i).2.val

namespace Batch
variable {g : Family ι} {J : Finset ι} {x : ι → Arc} (b : g.Batch J x)

def lists (r : ℚ) : Small.Lists ι where
  k := b.k
  G := b.G
  F := b.F
  mon := b.mon
  donors := b.fixed \ directSet J x
  scale := Model.falling r 2048 (b.fixed.card + b.k) * premium (b.fixed.image x) / b.denom
  scale0 := by
    refine div_nonneg (mul_nonneg ?_ ?_) b.pos.le
    · exact div_nonneg (prod_nonneg fun _ _ => le_max_right _ _) (by positivity)
    exact prod_nonneg fun _ _ => zero_le_one.trans (surcharge_ge _)

theorem small_eq (m : Finset ι) : (m \ directSet J x) ∩ Jᶜ = m \ J := by
  ext i
  simp only [mem_inter,mem_sdiff,mem_compl,directSet,mem_filter]
  tauto

theorem fits (r : ℚ) :
    (b.lists r).Fits (g.layout w) w g.early (directSet J x) Jᶜ
      (g.weight w r (directSet J x) x) := by
  constructor
  · intro p hp
    change (b.mon p \ directSet J x) \ Jᶜ = b.fixed \ directSet J x
    rw [← b.common p hp]
    ext i
    simp only [mem_sdiff,mem_compl,mem_inter]
    tauto
  · intro p hp
    change Fin b.k → Small.Marker at p
    have eq := b.common p hp
    have inj : Set.InjOn x (↑(b.mon p ∩ J) : Set ι) := eq.symm ▸ b.inj
    obtain ⟨v,_⟩ := b.tail p hp
    have size : (b.mon p \ J).card = b.k := by
      simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr v).symm
    have card : (b.mon p).card = b.fixed.card + b.k := by
      have a := card_inter_add_card_sdiff (b.mon p) J
      rw [eq,size] at a
      exact a.symm
    change g.weight w r (directSet J x) x (b.mon p) ≤ _
    rw [g.cost_eq w r inj,b.coeff p hp,card,largeSet,eq]
    dsimp only [lists]
    exact le_of_eq (by simp only [div_eq_mul_inv]; ac_rfl)
  dsimp only [lists]
  intro p hp
  obtain ⟨v,hv⟩ := b.tail p hp
  let e : ↥((b.mon p \ directSet J x) ∩ Jᶜ) ↪ ↥(b.mon p \ J) :=
    ⟨fun j => ⟨j.val,by rw [← small_eq (x := x)]; exact j.property⟩,
      fun _ _ he => Subtype.ext (Subtype.mk.inj he)⟩
  refine ⟨e.trans v.symm.toEmbedding,?_⟩
  intro j
  let i := v.symm (e j)
  have he : (v i).val = j.val := congrArg Subtype.val (v.apply_symm_apply (e j))
  refine ⟨(hv i).1,?_⟩
  change (g.layout w).atSite j.val = w.first g.first g.early (Small.age (p i)) (p i).2.val
  rw [← he]
  simp only [layout,(hv i).2.1,(hv i).2.2,Target.first]

#print axioms fits
end Batch

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
