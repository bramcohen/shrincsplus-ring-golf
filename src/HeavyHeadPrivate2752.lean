import HeavySlotColumns2752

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

namespace PrivateCell

theorem positive : ∀ a ∈ arcs, lo a < hi a := by
  decide +kernel

variable (xs : List Arc) (i : Fin xs.length)
def point := max (lo (xs.get i)) ((Iio i).sup (fun j => hi (xs.get j)))

theorem below (n : ℕ) (l : lo (xs.get i) < n)
    (earlier : ∀ k : Fin xs.length, k < i → hi (xs.get k) < n) :
    point xs i < n := by
  have le : (Iio i).sup (fun j => hi (xs.get j)) ≤ n-1 := by
    apply Finset.sup_le
    intro k hk
    have lt := earlier k (mem_Iio.mp hk)
    change hi (xs.get k) ≤ n-1
    omega
  exact max_lt l (by omega)

theorem minimal (e : Enumerated xs) : Minimal xs.toFinset := by
  have strict := List.pairwise_iff_get.mp e.increasing
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
  refine ⟨point xs i,mem_Ico.mpr ⟨le_max_left _ _,below xs i _
    (positive _ (e.valid _ (List.get_mem xs i))) (fun k hk => (strict k i hk).2)⟩,?_⟩
  intro b hb mem
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb)
  obtain ⟨l,h⟩ := mem_Ico.mp mem
  rcases lt_trichotomy j i with lt|rfl|gt
  · have le : hi (xs.get j) ≤ point xs i :=
      le_trans (Finset.le_sup (f := fun k => hi (xs.get k)) (mem_Iio.mpr lt)) (le_max_right _ _)
    exact (h.not_ge le).elim
  · rfl
  exact (l.not_gt (below xs i _ (strict i j gt).1 (fun k hk => e.prior k i j hk gt))).elim
end PrivateCell

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.PrivateCell.positive
#print axioms MarkerTerms.Menus.Book.PrivateCell.below
#print axioms MarkerTerms.Menus.Book.PrivateCell.minimal
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
