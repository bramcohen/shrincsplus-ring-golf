import Uniform2752InteriorBandBatch
import Uniform2752InteriorBandMenu

/-! Enumerate exactly the large interior donors in each batch.
Their order is arbitrary and shared by all lists in that batch. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset BandSites Columns Large Large.Direct RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Family
variable {ι : Type} (g : Family ι) (w : Target)

variable {g : Family ι} {J : Finset ι} {x : ι → Arc}

namespace Batch
variable (b : g.Batch J x)

def indices : Fin (b.fixed \ directSet J x).card ≃ ↥(b.fixed \ directSet J x) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

theorem fixed_mem (i : Fin (b.fixed \ directSet J x).card) : (b.indices i).val ∈ b.fixed :=
  (mem_sdiff.mp (b.indices i).property).1

theorem inside (i : Fin (b.fixed \ directSet J x).card) : Large.interior (x (b.indices i)) := by
  by_contra h
  exact (mem_sdiff.mp (b.indices i).property).2
    (mem_filter.mpr ⟨b.sub (b.fixed_mem i),h⟩)

end Batch

structure Catalog (g : Family ι) (J : Finset ι) (x : ι → Arc) where
  sets : Finset (Finset Arc)
  batch : Finset Arc → g.Batch J x
  coords : ∀ i ∈ J, g.indexed i (x i)
  valid : ∀ i ∈ J, x i ∈ arcs
  least : ∀ S ∈ sets, Minimal S
  image : ∀ S ∈ sets, (batch S).fixed.image x = S
  cover : ∀ m ∈ g.markers g.first, ∃ S ∈ sets, ∃ p ∈ (batch S).F, (batch S).mon p = m

namespace Catalog
variable (c : Catalog g J x)

def menu : Menu where
  sets := c.sets
  count S := ((c.batch S).fixed \ directSet J x).card
  arc S i := x ((c.batch S).indices i)
  inj S _ := fun i j eq => (c.batch S).indices.injective (Subtype.ext
    ((c.batch S).inj ((c.batch S).fixed_mem i) ((c.batch S).fixed_mem j) eq))
  member S hS i := by
    have mem := mem_image_of_mem x ((c.batch S).fixed_mem i)
    rw [c.image S hS] at mem
    exact mem
  inside S _ := (c.batch S).inside

include c in
theorem direct : g.DirectPart (directSet J x) x := by
  refine g.direct_part c.coords c.valid ?_ ?_
  · intro m hm
    obtain ⟨S,_,p,hp,rfl⟩ := c.cover m hm
    rw [(c.batch S).common p hp]
    exact (c.batch S).inj
  intro m hm
  obtain ⟨S,hS,p,hp,rfl⟩ := c.cover m hm
  rw [largeSet,(c.batch S).common p hp,c.image S hS]
  exact c.least S hS

theorem sites (r : ℚ) (S : Finset Arc) :
    ∃ v : Fin (c.menu.count S) ≃ ((c.batch S).lists r).donors, ∀ j,
      (g.layout w).atSite (v j) = tailSite w g.first g.early (c.menu.arc S j) ∧
        (v j).val ∉ directSet J x := by
  refine ⟨(c.batch S).indices,fun j => ⟨?_,(mem_sdiff.mp ((c.batch S).indices j).property).2⟩⟩
  have eq := c.coords _ ((c.batch S).sub ((c.batch S).fixed_mem j))
  have showSite (i : ι) (hi : g.indexed i (x i)) :
      (g.layout w).atSite i = tailSite w g.first g.early (x i) := by
    simp only [layout,hi.1,hi.2,tailSite,Target.first]
  exact showSite _ eq

#print axioms direct
#print axioms sites
end Catalog

end Family
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
