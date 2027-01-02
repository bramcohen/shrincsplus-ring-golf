import HeavySiteOccupied2752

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
open Contacts.Sieve.Later Contacts.Sieve.Columns.Fanout Uniform2752InteriorBandTariff
variable {q : ℕ} (B : Book X) (k : Fin 3) (a : Bucket q) (r : Ticket) (t : Turn)

theorem marker_mem (after : B.layout.first < t) (U : Finset X)
    (mem : U ∈ B.layout.markers t) (roles : ∀ x ∈ U, ∃ i, (B.layout.atSite x).role = .marker t i) :
    U ∈ B.layout.model.Mon t := by
  apply B.layout.member.mpr
  rw [Layout.valid,if_neg (ne_of_gt after)]
  exact .inr ⟨after,mem,roles⟩

theorem ordinary_pass (free : Setting) (u : Term q)
    (paid : t.val ∈ Paid.dates B.layout.first.val free (Meeting.actual k a r))
    (reg : Event.regular k a r) (after : B.layout.first < t) (early : t.val < 36)
    (nD : ¬ Paid.Witness.directVisit k a r t.val) (nO : ¬ Paid.Witness.outerVisit k a r t.val)
    (frame : FrameOf) (outer : frame.site = Cover.outer (Event.path k r) t.val)
    (key : X → Key) (S : Finset X) (grid : B.GridSites t frame key S)
    {z v d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z v d)
    (K : Uniform2752InteriorBandTariff.Consts) (hu : 0 < K.weight)
    (c : ℕ) (eq : c = (Wave.coverage q z v d).getD t.val 0)
    (ok : Contacts.Sieve.Later.Words.complete K q c = true)
    (fam : B.layout.markers t = family key S (polynomial K q c))
    (wt : ∀ U ∈ B.layout.markers t, B.layout.coeff t U =
      Contacts.Sieve.Later.coeff K.weight (polynomial K q c) (shape key U)) :
    1 ≤ score B.scheme (test u (B.seen k a)) (B.menu t) := by
  let seen := S.filter (B.seen k a t)
  have sub : seen ⊆ S := filter_subset _ _
  have h := Cover.paid_ordinary (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
    (Event.digits r) t.val early (reg.1 t.val t.isLt)
    (Paid.unresolved k B.layout.first.val a r free paid)
    nD nO frame outer vz book key S grid.valid grid.inj seen sub (B.occupied k a t grid) K hu
    (by rw [← eq]; exact ok)
  dsimp only at h
  rw [← eq,← fam] at h
  refine B.many_picks u (B.seen k a) (ne_of_gt after) _ _ ?_ ?_ ?_ h
  · intro U hU
    obtain ⟨mem,subU⟩ := mem_filter.mp hU
    exact B.marker_mem t after U mem (fun x hx => grid.role x (sub (subU hx)))
  · intro U hU x hx
    exact (mem_filter.mp ((mem_filter.mp hU).2 hx)).2
  intro U hU
  exact (wt U (mem_filter.mp hU).1).ge
end Book

end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.marker_mem
#print axioms MarkerTerms.Menus.Book.ordinary_pass
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
