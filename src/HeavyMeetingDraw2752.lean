import HeavyMeetingFirst2752
import HeavyPhysicalPath2752
import HeavyWordPrice2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)

def blockRank (z : Fin 11) (x : Ticket) := (splitRanks x.2).1 z

theorem digit_eq (x : Ticket) (i : Fin 4) :
    Event.digits x (4*z.val+i.val) = digitAt z.val (blockRank z x) i.val := by
  rw [Event.digits,ordinaryAt _ _ z (by omega)]
  unfold digitAt blockRank
  rw [show (4*z.val+i.val)%4 = i.val%4 by omega]

theorem strict_iff (x : Ticket) (i : Fin 4) :
    strict z (blockRank z r) (blockRank z x) i = true ↔
      Event.digits x (4*z.val+i.val) < Event.digits r (4*z.val+i.val) := by
  rw [digit_eq,digit_eq,strict,decide_eq_true_eq]

abbrev labels := participants (Event.tapes k a) (Event.path k r) (4*z.val)

def draw (l : ↥(labels k a r z)) : Draw (Fin (radix z.val)) :=
  (start (Event.tapes k a) (Event.path k r) (4*z.val) l,
   blockRank z (a l.val), bits (Event.turn (a l.val)) (4*z.val))

theorem draw_iff (l : ↥(labels k a r z)) (i : Fin 4) :
    i ∈ mask (strict z) (blockRank z r) (bits (Event.turn r) (4*z.val)) (draw k a r z l) ↔
      ((Event.path k (a l.val)).site (4*z.val+i.val) = (Event.path k r).site (4*z.val+i.val) →
        Event.turn (a l.val) (4*z.val+i.val) = Event.turn r (4*z.val+i.val) ∧
        Event.digits (a l.val) (4*z.val+i.val) < Event.digits r (4*z.val+i.val)) := by
  rw [← strict_iff]
  exact missed_iff (Event.tapes k a) (Event.path k r) l.val (4*z.val) _
    (strict z) _ _ (start_first _ _ _ l) i

#print axioms digit_eq
#print axioms strict_iff
#print axioms draw_iff
end Meeting
end
end Uniform2752.Heavy.Middle
