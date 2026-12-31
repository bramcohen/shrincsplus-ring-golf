import HeavyHeadPickRank2752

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
variable (h : Fits B k r J x b e)
include h

theorem on_left (i : X) (hi : i ∈ B.footprint b ∩ J) :
    ∃ j, (e (.inl j)).val = i := by
  obtain ⟨mem,hj⟩ := mem_inter.mp hi
  obtain ⟨a,eq⟩ := e.surjective ⟨i,mem⟩
  rcases a with j|j
  · exact ⟨j,congrArg Subtype.val eq⟩
  exact (h.right j (by rw [eq]; exact hj)).elim

theorem coords : (B.footprint b ∩ J).image x = b.1.toFinset := by
  ext a
  rw [mem_image,List.mem_toFinset,List.mem_iff_get]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := on_left B k r J x b e h i hi
    exact ⟨j,(h.arc j).symm⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,mem_inter.mpr ⟨(e (.inl j)).property,h.left j⟩,h.arc j⟩

theorem unique : Set.InjOn x (B.footprint b ∩ J) := by
  intro i hi j hj eq
  obtain ⟨u,rfl⟩ := on_left B k r J x b e h i hi
  obtain ⟨v,rfl⟩ := on_left B k r J x b e h j hj
  rw [h.arc,h.arc] at eq
  have same := (PrivateCell.distinct h.enum.increasing).get_inj_iff.mp eq
  rw [same]

theorem shown (i : X) (hi : i ∈ B.footprint b ∩ J) :
    (view B k r).Shows (B.layout.atSite i) (x i) := by
  obtain ⟨j,rfl⟩ := on_left B k r J x b e h i hi
  rw [h.arc]
  exact large B k r J x b e h j
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.on_left
#print axioms MarkerTerms.Menus.Book.Picks.coords
#print axioms MarkerTerms.Menus.Book.Picks.unique
#print axioms MarkerTerms.Menus.Book.Picks.shown
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
