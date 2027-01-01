import HeavyMarkerNaming2752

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

open Target.Owners
variable {q : ℕ} {k : Fin 3} {j : ℕ} {l : Timeline} {f : Setting}

namespace Reference
variable (h : Reference q k j l f) (z : Fin 11) (p : Orders l f)

structure Same (a : Bucket q) (r : Ticket) : Prop where
  helper : ∀ i, (Reentry.draw k (h.a i)).1 = (Reentry.draw k (a i)).1
  target : (Reentry.draw k h.r).1 = (Reentry.draw k r).1

variable {a : Bucket q} {r : Ticket} (g : h.Same a r)
include g in

theorem site (t : ℕ) (ht : t ≤ 44) (i : Fin q) :
    ((Event.path k (h.a i)).site t = (Event.path k h.r).site t) ↔
      (Event.path k (a i)).site t = (Event.path k r).site t := by
  simp only [← drawSite k _ t ht,g.helper,g.target]

include g in
theorem member (i : Fin q) :
    i ∈ Meeting.labels k h.a h.r z ↔ i ∈ Meeting.labels k a r z := by
  have eq : Meeting.visits (Event.tapes k h.a) (Event.path k h.r) (4*z.val) i =
      Meeting.visits (Event.tapes k a) (Event.path k r) (4*z.val) i := by
    ext u
    simp only [Meeting.visits,mem_filter,mem_univ,true_and]
    exact h.site g (4*z.val+u.val) (by omega) i
  simp only [Meeting.labels,Meeting.participants,mem_filter,eq]

def transfer (e : h.Same a r) : ↥(Meeting.labels k h.a h.r z) ≃ ↥(Meeting.labels k a r z) where
  toFun i := ⟨i.val,(h.member z e i.val).mp i.property⟩
  invFun i := ⟨i.val,(h.member z e i.val).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def moved (e : h.Same a r) := (h.order z p).trans (h.transfer z e)

theorem start_same (u : Lane (l z) (f z)) :
    (Meeting.draw k a r z (h.moved z p g u)).1 = h.listing.start p z u := by
  let i := h.listing.names p z u
  have old := h.first z p u
  have cur := Meeting.start_first (Event.tapes k a) (Event.path k r) (4*z.val) (h.moved z p g u)
  apply Fin.ext
  apply le_antisymm
  · by_contra! lt
    exact cur.2 _ lt ((h.site g (4*z.val+(h.listing.start p z u).val) (by omega) i).mp old.1)
  by_contra! lt
  exact old.2 _ lt ((h.site g (4*z.val+(Meeting.draw k a r z (h.moved z p g u)).1.val) (by omega) i).mpr cur.1)

end Reference

end MarkerTerms

#print axioms MarkerTerms.Reference.site
#print axioms MarkerTerms.Reference.member
#print axioms MarkerTerms.Reference.start_same
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
