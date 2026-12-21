import Uniform2754IncompleteD1TurnFacts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x x' : Ticket} {y y' : Fin n → Ticket}
variable {b b' : Trace n j}

theorem sameWaiting (dir : Event.turn x t = Event.turn x' t)
    (tr : atTime b t = atTime b' t) :
    waitingAt x b (t+1) = waitingAt x' b' (t+1) := by
  simp only [waitingAt,dir,tr]

theorem sameHelpers (h : Legal k x y b) (h' : Legal k x' y' b')
    (act : active k x y b t = active k x' y' b' t)
    (pend : waitingAt x b t = waitingAt x' b' t)
    (mode : modeOf x y b t = modeOf x' y' b' t)
    (keep : survivors k x y b t = survivors k x' y' b' t)
    (tr : atTime b t = atTime b' t) :
    (calendar k x y b).helpers t = (calendar k x' y' b').helpers t := by
  have wait : queued b t = queued b' t := by
    rw [←queuedAt x,←queuedAt x',pend]
  have freeEq : free x b t ↔ free x' b' t := by
    rw [(mode_spec h t).2.1,(mode_spec h' t).2.1,wait,mode]
  have stay : stays k x y b t ↔ stays k x' y' b' t := by
    rw [←survivors_card,←survivors_card,keep,act]
  have test : groupTest k x y b t ↔ groupTest k x' y' b' t := by
    simp only [groupTest,act,tr,freeEq,stay]
  have send : sends b t = sends b' t := by
    funext i
    rw [sends,sends,tr]
  simp only [calendar,test,act,send]

#print axioms sameHelpers
#print axioms sameWaiting
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
