import Uniform2752InteriorBandEdges
import Uniform2752InteriorBandMatching

/-! The three ordinary alternatives and the first-root alternatives.
All choices carry their actual sites. Extra arrivals and noncenter
guard witnesses are required outside the root choice. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites
open Finset RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι : Type} [Fintype ι]

/-- The witness families contain the marker products. Repeated sites in
one product have a single entry. Separate arrivals may share a date. -/
structure Layout (ι : Type) where
  atSite : ι → Site
  first : Slot
  markers : Slot → Finset (Finset ι)
  coeff : Slot → Finset ι → ℚ
  donor : ι → ℚ
  coeff0 : ∀ t m, 0 ≤ coeff t m
  donor0 : ∀ x, 0 ≤ donor x

namespace Layout
variable (L : Layout ι)

/-- Before the distinguished slot only D and O occur. After it
the outer marker products are also admitted. -/
def valid (t : Slot) (m : Finset ι) : Prop :=
  if t = L.first then
    m ∈ L.markers t ∧ ∀ x ∈ m, ∃ i, (L.atSite x).role = .first t i
  else
    (∃ x, m = {x} ∧ ((L.atSite x).role = .direct t ∨ (L.atSite x).role = .outer t)) ∨
    (L.first < t ∧ m ∈ L.markers t ∧ ∀ x ∈ m, ∃ i, (L.atSite x).role = .marker t i)

def model : Model ι Slot where
  root x := (L.atSite x).role.root
  Y := univ.filter fun x => (L.atSite x).role.root = none
  Mon t := univ.filter (L.valid t)
  κ := L.coeff
  δ x y := excess (L.atSite x) (L.atSite y)
  a := L.donor
  B := 2048

theorem member {t : Slot} {m : Finset ι} :
    m ∈ L.model.Mon t ↔ L.valid t m := by
  simp [model]

theorem owner {t : Slot} {m : Finset ι} (hm : m ∈ L.model.Mon t) {x : ι}
    (hx : x ∈ m) : L.model.root x = some t := by
  have h := (L.member).mp hm
  change (L.atSite x).role.root = some t
  unfold valid at h
  split at h
  · obtain ⟨_,e⟩ := h.2 x hx
    rw [e,Role.root]
  rcases h with ⟨y,rfl,h⟩ | ⟨_,_,h⟩
  · obtain rfl := mem_singleton.mp hx
    rcases h with e|e <;> rw [e,Role.root]
  · obtain ⟨_,e⟩ := h x hx
    rw [e,Role.root]

theorem allowed {t : Slot} {x y : ι} (own : L.model.root x = some t)
    (nz : L.model.δ x y ≠ 0) : L.model.allowed t y :=
  fun _ dest => donor_order (x := L.atSite x) (y := L.atSite y) own dest nz

theorem hyp {H : Slot → ℚ} {P : ι → ℚ}
    (sel : ∀ t, ∀ J ⊆ L.model.sitesOf t,
      ∑ m ∈ (L.model.Mon t).filter (fun m => J ⊆ m), L.coeff t m * ∏ s ∈ m, P s / 2048 ≤
        H t * ∏ x ∈ J, L.donor x) : L.model.Hyp H P := by
  refine ⟨by change (0 : ℚ) < 2048; norm_num,L.coeff0,fun x y => excess_nonneg _ _,
    L.donor0,fun _ h => (mem_filter.mp h).2,fun _ _ h _ hx => L.owner h hx,sel⟩

#print axioms owner
#print axioms allowed
#print axioms hyp
end Layout
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites
