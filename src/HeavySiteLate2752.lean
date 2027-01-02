import HeavySiteOrdinary2752
import HeavySiteKey2752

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

open EndTree (forest Mark)

structure LateSites (frame : FrameOf) (b : ℕ) (name : Mark → X) : Prop where
  valid : b ≤ 1
  outer : frame.site = Cover.outer (Event.path k r) t.val
  role : ∀ U ∈ forest (44-t.val) b, ∀ z ∈ U, ∃ i, (B.layout.atSite (name z)).role = .marker t i
  positions : ∀ U ∈ forest (44-t.val) b, ∀ z ∈ U, B.RepresentsAt t frame (name z) z.1 z.2
  fam : B.layout.markers t = (forest (44-t.val) b).image (fun U => U.image name)
  wt : ∀ U ∈ B.layout.markers t, B.layout.coeff t U = 1

theorem late_pass (u : Term q) (after : B.layout.first < t)
    {frame : FrameOf} {b : ℕ} {name : Mark → X} (data : B.LateSites k r t frame b name) :
    Paid.Witness.ForestPass k B.scheme (B.menu t) (test u (B.seen k a)) a r t.val := by
  refine ⟨frame,b,data.outer,data.valid,?_⟩
  intro U hU hits
  have mem : U.image name ∈ B.layout.markers t := by
    rw [data.fam]
    exact mem_image_of_mem _ hU
  refine B.one_pick u (B.seen k a) (ne_of_gt after) (U.image name)
    (B.marker_mem t after _ mem ?_) ?_ (data.wt _ mem).ge
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact data.role U hU z hz
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact B.marker_seen k a t (data.positions U hU z hz) (hits z hz)
end Book

end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.late_pass
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
