import Uniform2754IncompleteD1ObservedStep
import Uniform2754IncompleteD1SharedHelpers

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x x' : Ticket}
variable {y y' : Fin n → Ticket} {b b' : Trace n j} {c : Choice n}
variable {e : Frame.Exposure k t u} {z : TurnCase n} {q : Tariff n j} {H : Conditions n}

structure Agreed (k : Fin 3) (t : ℕ) (x : Ticket) (y : Fin n → Ticket) (b : Trace n j)
    (x' : Ticket) (y' : Fin n → Ticket) (b' : Trace n j) : Prop where
  activeEq : active k x y b (t+1) = active k x' y' b' (t+1)
  waitEq : waitingAt x b (t+1) = waitingAt x' b' (t+1)
  datesEq : observed k x y b (t+1) = observed k x' y' b' (t+1)
  helpEq : (calendar k x y b).helpers t = (calendar k x' y' b').helpers t

theorem agreeNext (legal : Legal k x y b) (law : Legal k x' y' b')
    (p : requirement e z q c x y b) (p' : requirement e z q c x' y' b')
    (act : e.activeSet = active k x y b t) (act' : e.activeSet = active k x' y' b' t)
    (wait : e.waiting = waitingAt x b t) (wait' : e.waiting = waitingAt x' b' t)
    (dates : observed k x y b t = observed k x' y' b' t)
    (site : (Event.path k x).site t = (Event.path k x').site t)
    (fixed : ∀ i ∈ busySet e ∪ affected c, FixedAt k (t+1) (H i))
    (hy : history H y) (hy' : history H y') :
    Agreed k t x y b x' y' b' := by
  obtain ⟨_,kept,mode,old,_⟩ := turnFacts e act wait p.1.2.2
  obtain ⟨_,kept',mode',old',_⟩ := turnFacts e act' wait' p'.1.2.2
  have bit := (caseJoin p p).1.2.trans (caseJoin p p').1.2.symm
  have tr := sameAction bit p.2 p'.2
  have touch := sameTouched (old.symm.trans old') tr
  have eq : (Event.path k x).site (t+1) = (Event.path k x').site (t+1) := by
    rw [Path.follows,Path.follows,site,
      show (Event.path k x).dir t = (Event.path k x').dir t from bit]
  refine ⟨sameActive touch eq ?_ hy hy',sameWaiting bit tr,?_,
    sameHelpers legal law (act.symm.trans act') (wait.symm.trans wait')
      (mode.symm.trans mode') (kept.symm.trans kept') tr⟩
  · intro i hi
    apply fixed
    rw [busySet,old,←eventLanes p.2]
    exact mem_union.mpr (.inr hi)
  rw [observed_next,observed_next,touch,dates]

#print axioms agreeNext
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
