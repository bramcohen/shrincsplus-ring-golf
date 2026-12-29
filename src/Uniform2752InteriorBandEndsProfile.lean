import Uniform2752InteriorBandDirectPrice
import Uniform2752InteriorBandErase

/-! The two age fields of a minimal row. Zero denotes absence
and a present age is recorded plus one. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

def tag (f : Arc → Prop) (S : Finset Arc) :=
  ∑ x ∈ S.filter f, (x.1.val+1)

theorem zero (f : Arc → Prop) (S : Finset Arc) : tag f S = 0 ↔ ¬ ∃ x ∈ S, f x := by
  constructor
  · rintro h ⟨x,hx,e⟩
    have le : x.1.val+1 ≤ tag f S := single_le_sum (f := fun y : Arc => y.1.val+1)
      (fun y _ => Nat.zero_le _) (mem_filter.mpr ⟨hx,e⟩)
    omega
  intro h
  have eq : S.filter f = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    h ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  simp [tag,eq]

theorem edge : ∀ x ∈ arcs, (far x ↔ lo x = 0) ∧ (near x ↔ hi x = 128) ∧
    lo x < hi x := by decide +kernel

theorem alone {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    {f : Arc → Prop} (side : f = far ∨ f = near) {x y : Arc}
    (hx : x ∈ S) (hy : y ∈ S) (a : f x) (b : f y) : x = y := by
  by_contra ne
  have first := edge x (valid hx)
  have last := edge y (valid hy)
  rcases side with rfl|rfl
  · have eq := (first.1.mp a).trans (last.1.mp b).symm
    exact eq.not_lt (m.strict hx hy ne eq.le).1
  have eq := (first.2.1.mp a).trans (last.2.1.mp b).symm
  rcases le_total (lo x) (lo y) with h|h
  · exact eq.not_lt (m.strict hx hy ne h).2
  exact eq.symm.not_lt (m.strict hy hx (Ne.symm ne) h).2

theorem present {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs)
    {f : Arc → Prop} (side : f = far ∨ f = near) {x : Arc} (hx : x ∈ S) (a : f x) :
    tag f S = x.1.val+1 := by
  have eq : S.filter f = {x} := by
    ext y
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => alone m valid side h.1 hx h.2 a,by rintro rfl; exact ⟨hx,a⟩⟩
  simp [tag,eq]

#print axioms present
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
