import Uniform2752InteriorBandFamily

/-! Construct the two physical first payments from the marker
families. Only the interior assignment sum uses non-direct sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} [Fintype ι] (g : Family ι) (w : Target)

variable {H : Slot → ℚ} {P : ι → ℚ} {D : Finset Slot} {r fee : ℚ}

theorem markers_of {m : Finset ι} (hm : m ∈ (g.layout w).model.Mon g.first) :
    m ∈ g.markers g.first := by
  have h := (g.layout w).member.mp hm
  rw [Layout.valid,if_pos (show g.first = (g.layout w).first from rfl)] at h
  exact h.1

structure DirectPart (T : Finset ι) (x : ι → Arc) : Prop where
  coords : ∀ i ∈ T, g.indexed i (x i)
  valid : ∀ i ∈ T, x i ∈ donors
  distinct : ∀ m ∈ g.markers g.first, Set.InjOn x (↑(m ∩ T) : Set ι)
  minimal : ∀ m ∈ g.markers g.first, Minimal ((m ∩ T).image x)

def surchargeAt (T : Finset ι) (x : ι → Arc) (i : ι) : ℚ :=
  if i ∈ T then surcharge (x i) else 1

theorem mixed {T : Finset ι} {x : ι → Arc} (directPart : g.DirectPart T x)
    (h : (g.layout w).model.Hyp H P)
    (pay : ∀ c, (g.layout w).model.ok D c → ∀ W ⊆ (g.layout w).model.nonheads D c,
      ∑ m ∈ (g.layout w).model.Mon g.first, (g.layout w).model.baseCost g.first r m *
        (∏ i ∈ m, surchargeAt T x i) * (g.layout w).model.residual (surchargeAt T x) (m \ T) W ≤
        fee * ∏ y ∈ W, 26 * rho ((g.frame w).offset ((g.layout w).atSite y)) / 2048) :
    (g.frame w).Payment (g.layout w) D false fee r := by
  refine Large.Direct.Frame.mixed_payment (x := x) h (g.destinations w D) T ?_ ?_ pay
  · intro i
    unfold surchargeAt
    split
    · exact surcharge_ge _
    exact le_rfl
  intro m hm
  have mem := g.markers_of w hm
  refine ⟨g.represent w (fun i hi => directPart.coords i (mem_inter.mp hi).2)
    (directPart.distinct m mem) (directPart.minimal m mem),?_,?_⟩
  · exact image_subset_iff.mpr fun i hi => directPart.valid i (mem_inter.mp hi).2
  exact fun i hi => if_pos (mem_inter.mp hi).2

theorem triple {x : ι → Arc} (h : (g.layout w).model.Hyp H P)
    (sets : ∀ m ∈ g.markers g.first, (∀ i ∈ m, g.indexed i (x i)) ∧ Set.InjOn x m ∧
      Minimal (m.image x) ∧ ∃ xs ∈ triples, m.image x ⊆ xs.toFinset)
    (pay : ∑ m ∈ (g.layout w).model.Mon g.first, (g.layout w).model.baseCost g.first r m ≤ fee) :
    (g.frame w).Payment (g.layout w) D true fee r := by
  refine Large.Direct.Frame.triple_payment (x := x) h (g.destinations w D) ?_ pay
  intro m hm
  obtain ⟨coords,inj,mini,xs,mem,sub⟩ := sets m (g.markers_of w hm)
  exact ⟨g.represent w coords inj mini,sub.trans (triple_sub xs mem)⟩

#print axioms mixed
#print axioms triple
end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
