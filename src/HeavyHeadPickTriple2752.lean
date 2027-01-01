import HeavyHeadPickRight2752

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
include h e

theorem three_size (empty : b.2 = []) (tr : b.1 ∈ triples) :
    (B.footprint b).card = 3 := by
  rw [card B b e]
  simp [Pick,empty,(triples_full _ tr).1]

theorem direct_three (empty : b.2 = []) (tr : b.1 ∈ triples) :
    (view B k r).DirectSites true B.layout.atSite x (fun _ => 1) (B.footprint b ∩ univ) := by
  rw [inter_univ,← all_large B k r J x b e h empty]
  refine ⟨shown B k r J x b e h,unique B k r J x b e h,?_,?_,fun _ _ => rfl⟩
  · rw [coords B k r J x b e h]
    exact PrivateCell.minimal b.1 h.enum
  rw [coords B k r J x b e h]
  exact Large.Direct.triple_sub _ tr
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.three_size
#print axioms MarkerTerms.Menus.Book.Picks.direct_three
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
