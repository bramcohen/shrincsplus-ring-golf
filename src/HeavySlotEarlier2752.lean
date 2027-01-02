import HeavySlotSequence2752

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

namespace Sequence

variable (D : X → ℕ) (U : Finset X) {n : ℕ} (e : Fin n ≃ ↥U)
variable {Y : Type} [Fintype Y] (idx : Y → Fin n) (offset : ℕ)

structure ClassOrder where
  rank : Y ≃ Fin (Fintype.card Y)
  value : ∀ i, D (e (idx i)).val = offset + (rank i).val
  time : ∀ i j, rank i < rank j →
    (B.layout.atSite (e (idx i)).val).role.date ≤ (B.layout.atSite (e (idx j)).val).role.date

variable {B D U e idx offset}
variable (ord : Ordered B D U e) (c : ClassOrder B D U e idx offset)
include ord in
theorem earlier_iff (i j : Y) : idx i < idx j ↔ c.rank i < c.rank j := by
  have go (a b : Y) (lt : c.rank a < c.rank b) : idx a < idx b := by
    apply lt_of_not_ge
    intro ge
    have eq := le_antisymm (ord.dates ge) (c.time a b lt)
    have h := ord.tie _ _ ge eq
    rw [c.value,c.value] at h
    omega
  refine ⟨fun h => ?_,go i j⟩
  rcases lt_trichotomy (c.rank i) (c.rank j) with lt|eq|gt
  · exact lt
  · exact False.elim (h.ne (congrArg idx (c.rank.injective eq)))
  exact False.elim (h.not_ge (go _ _ gt).le)

include ord c in
theorem deduction (i : Y) :
    D (e (idx i)).val = offset + (univ.filter fun a => idx a < idx i).card := by
  rw [c.value]
  congr 1
  have eq : (univ.filter fun a => idx a < idx i).image (fun a => (c.rank a).val) =
      range (c.rank i).val := by
    ext r
    constructor
    · intro hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr ((earlier_iff ord c a i).mp (mem_filter.mp ha).2)
    intro hr
    have h := mem_range.mp hr
    obtain ⟨a,ha⟩ := c.rank.surjective ⟨r,h.trans (c.rank i).isLt⟩
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(earlier_iff ord c a i).mpr ?_⟩,?_⟩
    · rw [ha]
      exact h
    rw [ha]
  have inj : Function.Injective (fun a => (c.rank a).val) :=
    fun _ _ h => c.rank.injective (Fin.ext h)
  rw [← card_image_of_injective _ inj,eq,card_range]

end Sequence

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Sequence.earlier_iff
#print axioms MarkerTerms.Menus.Book.Sequence.deduction
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
