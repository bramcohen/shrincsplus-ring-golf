import HeavySiteLive2752
import HeavySiteMenuPass2752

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
variable {q : ℕ} (B : Book X) (k : Fin 3) (a : Bucket q) (r : Ticket) (t : BandSites.Slot)

def seen (_ : BandSites.Slot) (x : X) :=
  Visited (Event.tapes k a) (B.layout.atSite x).role.date (B.layout.atSite x).point

structure Singletons : Prop where
  direct : 1024 < Event.width k * 2^t.val →
    ∃ x, (B.layout.atSite x).role = .direct t ∧
      (B.layout.atSite x).point = Cover.siteD (Event.path k r) t.val ∧ 1 ≤ B.layout.coeff t {x}
  outer : 1024 < Event.width k * 2^(t.val+1) →
    ∃ x, (B.layout.atSite x).role = .outer t ∧
      (B.layout.atSite x).point = Cover.siteO (Event.path k r) t.val ∧ 1 ≤ B.layout.coeff t {x}

theorem single_pass (u : Term q) (diff : t ≠ B.layout.first) (haveSites : B.Singletons k r t)
    (visit : Paid.Witness.directVisit k a r t.val ∨ Paid.Witness.outerVisit k a r t.val) :
    Paid.Witness.PaidOne B.scheme (B.menu t) (test u (B.seen k a)) := by
  rcases visit with d|o
  · obtain ⟨x,hx,site,cost⟩ := haveSites.direct (LiveSite.direct k a r _ d)
    refine B.one_pick u (B.seen k a) diff {x} ?_ ?_ cost
    · apply B.layout.member.mpr
      rw [Layout.valid,if_neg diff]
      exact .inl ⟨x,rfl,.inl hx⟩
    intro y hy
    obtain rfl := mem_singleton.mp hy
    unfold seen
    rw [hx,Role.date,site]
    exact d
  obtain ⟨x,hx,site,cost⟩ := haveSites.outer (LiveSite.outer k a r _ o)
  refine B.one_pick u (B.seen k a) diff {x} ?_ ?_ cost
  · apply B.layout.member.mpr
    rw [Layout.valid,if_neg diff]
    exact .inl ⟨x,rfl,.inr hx⟩
  intro y hy
  obtain rfl := mem_singleton.mp hy
  unfold seen
  rw [hx,Role.date,site]
  exact o

end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.single_pass
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
