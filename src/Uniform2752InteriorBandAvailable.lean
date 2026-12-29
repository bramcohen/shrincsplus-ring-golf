import Uniform2752InteriorBandExtensions

/-! Restrict lower classes using one chosen largest interval.
The full class remains available for ties at the largest weight. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} (kind : X → Kind) {F : Finset (Finset X)} {J S : Finset X}
  {N K : Counts}

def allowed (S : Finset X) (compatible : X → X → Prop) (x : X) (i : Kind) :=
  (part kind S i).filter (compatible x)

theorem extension_bound (r : Kind) (rel : X → X → Prop)
    (legal : ∀ m ∈ F, J ⊆ m ∧ counts kind m = K)
    (pool : ∀ m ∈ F, m ⊆ S)
    (pair : ∀ m ∈ F, ∀ x ∈ m, ∀ y ∈ m, kind y < kind x → rel x y)
    (peak : 0 < K r) (endAt : ∀ i, r < i → K i = 0)
    (full : (part kind S r).card ≤ N r)
    (fewer : ∀ x ∈ part kind S r, ∀ i < r, (allowed kind S rel x i).card ≤ N i) :
    F.card ≤ ∏ i, choices N K (counts kind J) i := by
  refine extensions kind r legal full (fun m hm => part_mono kind (pool m hm) r) ?_
  intro T hT i ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hT
  rcases lt_or_gt_of_ne ne with lt|gt
  · have big : 0 < (part kind a r).card := by
      change 0 < counts kind a r
      rw [(legal a ha).2]
      exact peak
    obtain ⟨x,hx⟩ := card_pos.mp big
    refine ⟨_,fewer x (part_mono kind (pool a ha) r hx) i lt,?_⟩
    intro m hm eq y hy
    have inM : x ∈ m := (mem_filter.mp (eq.symm ▸ hx : x ∈ part kind m r)).1
    have low : kind y < kind x := by rw [(mem_filter.mp hy).2,(mem_filter.mp hx).2]; exact lt
    exact mem_filter.mpr ⟨part_mono kind (pool m hm) i hy,pair m hm x inM y
      (mem_filter.mp hy).1 low⟩
  refine ⟨∅,by simp,fun m hm _ => ?_⟩
  have zero : (part kind m i).card = 0 := by
    change counts kind m i = 0
    rw [(legal m hm).2,endAt i gt]
  rw [card_eq_zero.mp zero]

#print axioms extension_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
