import HeavyHeadAssembly2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

namespace Bundle
variable {B f} {J : Finset X} (t : B.Bundle f J x)
theorem direct_sites (S : Finset Arc) (hs : S ∈ t.sets) :
    f.DirectSites false B.layout.atSite x (extra J x)
      (t.fixed S ∩ Contacts.Sieve.Family.directSet J x) := by
  have sub : (t.fixed S ∩ Contacts.Sieve.Family.directSet J x).image x ⊆ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (show (t.fixed S).image x ⊆ S from by rw [t.coords S hs])
      (mem_image_of_mem x (mem_inter.mp hi).1)
  refine ⟨fun i hi => t.showsSite S hs i (mem_inter.mp hi).1,
    (t.unique S hs).mono (fun _ hi => (mem_inter.mp hi).1),
    (t.minimal S hs).subset sub,?_,?_⟩
  · intro z hz
    have valid := t.valid S hs (sub hz)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact Contacts.Sieve.Family.direct_valid valid (mem_filter.mp (mem_inter.mp hi).2).2
  intro i hi
  exact if_pos (mem_inter.mp hi).2

theorem images (t : B.Bundle f J x) (ok : ∀ y, f.Allowed (B.layout.atSite y))
    (edge : ∀ i y, B.edge i y * 2048 ≤ excess (B.layout.atSite i) (B.layout.atSite y)) :
    B.Images f false x (extra J x) (Contacts.Sieve.Family.directSet J x) := by
  refine ⟨ok,edge,?_⟩
  intro b hb
  obtain ⟨S,hs,p,hp,rfl⟩ := t.cover b hb
  have eq : B.footprint (t.xs S,List.ofFn p) ∩ Contacts.Sieve.Family.directSet J x =
      t.fixed S ∩ Contacts.Sieve.Family.directSet J x := by
    rw [← t.common S hs p hp]
    ext i
    simp only [mem_inter,Contacts.Sieve.Family.directSet,mem_filter]
    tauto
  rw [eq]
  exact t.direct_sites S hs

theorem heads (R : ℚ) (grid : (t.assemble R).Grid)
    (ok : ∀ y, f.Allowed (B.layout.atSite y))
    (edge : ∀ i y, B.edge i y * 2048 ≤ excess (B.layout.atSite i) (B.layout.atSite y))
    {N : X → ℕ} {p : X → ℚ} (num : B.Numbered N) (cap : B.Quoted p R) :
    jointHeads B.principal (clipped p N)
      (fun y => B.headInterior f false y + B.headDirect f false y) :=
  grid.eight.heads (extra_ge J x) (t.images ok edge) num cap
end Bundle

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Bundle.direct_sites
#print axioms MarkerTerms.Menus.Book.Bundle.images
#print axioms MarkerTerms.Menus.Book.Bundle.heads
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
