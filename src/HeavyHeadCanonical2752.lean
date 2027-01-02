import HeavyHeadPrivate2752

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
variable (xs : List Arc) (e : Enumerated xs)

theorem distinct {ys : List Arc} (h : ys.Pairwise fun a b => lo a < lo b ∧ hi a < hi b) :
    ys.Nodup := h.imp (by
      intro a b lt eq
      subst b
      exact (lt_irrefl _) lt.1)

include e in
theorem canonical : ordered xs.toFinset = xs := by
  have sort := (minimal xs e).sorted
  have perm : (ordered xs.toFinset).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (distinct sort) (distinct e.increasing)).mpr
    intro a
    rw [mem_ordered,List.mem_toFinset]
  refine List.Perm.eq_of_pairwise ?_ sort e.increasing perm
  intro a b _ _ lt gt
  exact (lt.1.not_ge gt.1.le).elim

include e in
theorem sub : xs.toFinset ⊆ arcs := fun a ha => e.valid a (List.mem_toFinset.mp ha)

include e in
theorem restore (ys : List Arc) (other : Enumerated ys) (eq : xs.toFinset = ys.toFinset) :
    xs = ys := (canonical xs e).symm.trans ((congrArg ordered eq).trans (canonical ys other))
end PrivateCell

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.PrivateCell.distinct
#print axioms MarkerTerms.Menus.Book.PrivateCell.canonical
#print axioms MarkerTerms.Menus.Book.PrivateCell.sub
#print axioms MarkerTerms.Menus.Book.PrivateCell.restore
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
