import HeavyHeadPickFunctions2752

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
namespace Picks
variable (k : Fin 3) (r : Ticket) (J : Finset X) (x : X → Arc)
  (b : PairKey) (e : Pick b.1 b.2 ≃ ↥(B.footprint b))
variable (D : X → ℕ) (n : List Arc → ℕ) (fixed : List Arc → Finset X)
variable (lot : Lot B k r J x D)
variable (size : Uniform B J n fixed)

def bundle (family : Lot B k r J x D) (shape : Uniform B J n fixed) :
    B.Bundle (view B k r) J x where
  sets := sets B
  xs := ordered
  k S := n (ordered S)
  fixed S := fixed (ordered S)
  F := vectors B n
  set_eq := fun _ _ => ordered_set _
  sub := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    rw [canon B k r J x D family b hb,← shape.fixed_eq b hb]
    exact inter_subset_right
  coords := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨e,h,_⟩ := family b hb
    rw [canon B k r J x D family b hb,← shape.fixed_eq b hb]
    exact coords B k r J x b e h
  unique := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨e,h,_⟩ := family b hb
    rw [canon B k r J x D family b hb,← shape.fixed_eq b hb]
    exact unique B k r J x b e h
  minimal := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨_,h,_⟩ := family b hb
    exact PrivateCell.minimal _ h.enum
  valid := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨_,h,_⟩ := family b hb
    exact PrivateCell.sub _ h.enum
  showsSite := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨e,h,_⟩ := family b hb
    rw [canon B k r J x D family b hb,← shape.fixed_eq b hb]
    exact shown B k r J x b e h
  zero := by
    intro S hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    rw [canon B k r J x D family b hb]
    exact shape.zero b hb
  common := fun S _ p hp => shape.fixed_eq (ordered S,List.ofFn p) (mem_filter.mp hp).2
  small := fun S _ => small_vector B k r J x D n family S
  cover := cover B k r J x D n fixed family shape
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.bundle
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
