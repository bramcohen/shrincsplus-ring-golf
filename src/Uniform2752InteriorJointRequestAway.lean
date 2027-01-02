import Uniform2752InteriorJointMarkerAway
import Uniform2752InteriorJointRetainedWitness

/-! JointRequestAway2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
variable (k : Fin 3) (a : Bucket q) (r : Ticket)
local notation "p" => Event.tapes k a
local notation "w" => Event.path k r

theorem requestAway (u t : ℕ) (lo : u ≤ t) (hi : t < u+4)
    (S : SlotData) (frame : S.frame.site = outer w t) (o : OrdTerm)
    (nz : slotMass p w (Event.digits ∘ a) (Event.digits r) S t o ≠ 0)
    (x : Needs o) (l : Fin q) (hit : request p w S t o x l) :
    l ∉ centersAt k a r (u+4) := by
  have eq : S.frame = FrameOf.mk (outer w t) S.frame.reverse := by rw [← frame] <;> rfl
  cases o with
  | unit => exact Empty.elim x
  | direct => exact directAway k a r t u lo hi l hit
  | outer => exact outerAway k a r t u lo hi l hit
  | earlyPoly m =>
    change S.frame.marker p (t+2) x.val.1.val x.val.2.val l at hit
    rw [eq] at hit
    exact markerAway k a r t u lo hi _ _ (Nat.le_of_lt_succ x.val.1.isLt) l _ hit
  | lateTree m =>
    unfold slotMass at nz
    split at nz
    · rename_i h
      have age := BandSites.Layout.forest_age h.2.2.2.2.2.1 x.property
      have late := h.2.2.1
      change S.frame.marker p (t+2) x.val.1 x.val.2 l at hit
      rw [eq] at hit
      exact markerAway k a r t u lo hi _ x.val.1 (by omega) l _ hit
    · exact (nz rfl).elim

theorem orderedAway {J : Type} (f : J ↪ Fin q) (tag : Pins J)
    (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ) (i : TermIndex q) :
    let Y := putCols k f (a,r) tag
    let S := fromTickets k q lo hi menu
    let d := S.get Y.1 Y.2
    orderedTerm S Y a r i ≠ 0 → ∀ t : Fin 44, ∀ x : Needs (i.2.1 t), ∀ l,
      request p w (d.slot t) t.val (i.2.1 t) x l →
      l ∉ centersAt k a r (4*(t.val/4)+4) := by
  intro Y S d nz t x l hit
  have frame : (d.slot t).frame.site = outer w t.val := outerPut k r tag.2 t.val t.isLt
  refine requestAway k a r (4*(t.val/4)) t.val (by omega) (by omega) _ frame _ ?_ x l hit
  intro zero
  unfold orderedTerm at nz
  exact right_ne_zero_of_mul (left_ne_zero_of_mul nz) (prod_eq_zero (mem_univ t) zero)

#print axioms requestAway
#print axioms orderedAway
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
