import Uniform2754HighSourceAxes
import Uniform2754HighSourceOrderedEventOrdLinkLocal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket)

def initialRate := 1 / (Event.width k : ℚ)

theorem initial_owner (y : Ticket) :
    onS k x y 0 ↔ Event.owner k y = Event.owner k x := by
  unfold onS
  rw [Fin.ext_iff,Fin.ext_iff]
  rfl

theorem initial_event : probability (fun y => onS k x y 0) = initialRate k := by
  have he : (fun y => onS k x y 0) = (fun y => Event.owner k y = Event.owner k x) :=
    funext fun y => propext (initial_owner k x y)
  rw [he,probability,ticketAxes k (fun u _ _ => Masks.ind (u = Event.owner k x))]
  simp only [avgConst]
  rw [avg,sum_eq_single (Event.owner k x)]
  · simp [Masks.ind,initialRate]
  · intro i _ hi
    simp [Masks.ind,hi]
  simp

theorem initial_bool (F : Bool → ℚ) :
    avg (fun y => F (decide (onS k x y 0))) =
      (1-initialRate k) * F false + initialRate k * F true := by
  have he : (fun y => F (decide (onS k x y 0))) =
      fun y => F false + if onS k x y 0 then F true - F false else 0 := by
    funext y
    by_cases h : onS k x y 0 <;> simp [h]
  rw [he,avgPlus,avgConst]
  change F false + weight (fun y => onS k x y 0) (fun _ => F true - F false) = _
  rw [weight_const,initial_event]
  ring

#print axioms initial_bool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
