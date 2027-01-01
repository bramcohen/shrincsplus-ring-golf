import HeavyHeadPickTriple2752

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

def Lot := ∀ b ∈ B.choices, ∃ e : Pick b.1 b.2 ≃ ↥(B.footprint b),
  Fits B k r J x b e ∧ Nonempty (Run.FirstRank B e D)

def sets := B.choices.image (fun b => b.1.toFinset)

structure Uniform : Prop where
  fixed_eq : ∀ b ∈ B.choices, B.footprint b ∩ J = fixed b.1
  length : ∀ b ∈ B.choices, b.2.length = n b.1
  zero : ∀ b ∈ B.choices, (gaps b.1.toFinset).card = 0 → n b.1 = 0

variable (lot : Lot B k r J x D)
include lot

theorem owned : B.Owned := by
  intro b hb
  obtain ⟨e,h,_⟩ := lot b hb
  exact rooted B k r J x b e h

theorem numbered_all : B.Numbered D := by
  intro b hb
  obtain ⟨e,_,⟨rank⟩⟩ := lot b hb
  exact numbered B b e D rank

theorem canon (b : PairKey) (hb : b ∈ B.choices) : ordered b.1.toFinset = b.1 := by
  obtain ⟨_,fit,_⟩ := lot b hb
  exact PrivateCell.canonical b.1 fit.enum

theorem three (T : Finset (List Arc)) (sub : T ⊆ triples)
    (hs : ∀ b ∈ B.choices, b.1 ∈ T) (empty : ∀ b ∈ B.choices, b.2 = []) :
    B.Three T := by
  refine ⟨hs,empty,?_⟩
  intro b hb
  obtain ⟨e,h,_⟩ := lot b hb
  exact three_size B k r J x b e h (empty b hb) (sub (hs b hb))
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.owned
#print axioms MarkerTerms.Menus.Book.Picks.numbered_all
#print axioms MarkerTerms.Menus.Book.Picks.canon
#print axioms MarkerTerms.Menus.Book.Picks.three
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
