import HeavyHeadPicks2752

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

include e in
theorem card : (B.footprint b).card = Fintype.card (Pick b.1 b.2) :=
  (Fintype.card_coe _).symm.trans (Fintype.card_congr e.symm)

theorem numbered (D : X → ℕ) (rank : Run.FirstRank B e D) :
    Set.BijOn D (B.footprint b) (range (B.footprint b).card) := by
  have value (i : ↥(B.footprint b)) : D i.val = (rank.rank (e.symm i)).val := by
    rw [← rank.value,e.apply_symm_apply]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    apply mem_range.mpr
    rw [card B b e,value ⟨i,hi⟩]
    exact Fin.isLt _
  · intro i hi j hj eq
    have same : e.symm ⟨i,hi⟩ = e.symm ⟨j,hj⟩ := by
      apply rank.rank.injective
      apply Fin.ext
      exact (value ⟨i,hi⟩).symm.trans (eq.trans (value ⟨j,hj⟩))
    exact congrArg Subtype.val (e.symm.injective same)
  intro n hn
  have lt := mem_range.mp hn
  rw [card B b e] at lt
  obtain ⟨a,ha⟩ := rank.rank.surjective ⟨n,lt⟩
  exact ⟨(e a).val,(e a).property,(rank.value a).trans (congrArg Fin.val ha)⟩

include h in
theorem rooted (i : X) (hi : i ∈ B.footprint b) :
    (B.layout.atSite i).role.root = some B.layout.first := by
  obtain ⟨a,eq⟩ := e.surjective ⟨i,hi⟩
  obtain ⟨z,role,_⟩ := h.roles a
  rw [eq] at role
  change (B.layout.atSite i).role = _ at role
  rw [role,Role.root]
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.card
#print axioms MarkerTerms.Menus.Book.Picks.numbered
#print axioms MarkerTerms.Menus.Book.Picks.rooted
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
