import Uniform2754IncompleteD1RecoverChoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x x' : Ticket}
variable {y y' : Fin n → Ticket} {b b' : Trace n j} {q : Tariff n j}
variable {e : Frame.Exposure k t u} {z : TurnCase n} {c : Choice n}

def child (e : Frame.Exposure k t u) (z : TurnCase n) (x : Ticket) (b : Trace n j)
    (c : Choice n) (s : State) (factor : ℚ) : Frame n j :=
  ⟨b,parentTurn u.P t z.parent,pins k t x (z.lanes e.waiting u.H e.activeSet t) c,s,factor⟩

theorem childHit (s : State) (factor : ℚ) (p : requirement e z q c x y b)
    (p' : requirement e z q c x' y' b') (legal : Legal k x' y' b')
    (site : (Event.path k x).site t = (Event.path k x').site t) :
    Frame.holds (t+1) (child e z x b c s factor) x' y' b' := by
  obtain ⟨parent,lanes,tr⟩ := caseJoin p p'
  have dir := (caseJoin p p).1.2.trans parent.2.symm
  refine ⟨parent,?_,tr⟩
  simp only [child]
  rw [pinsEq site dir]
  exact pinsHit legal lanes _ p'.2

theorem childRecover {s : State} {factor : ℚ} (p : requirement e z q c x y b)
    (pos : 0 < q b' x' y') (h : Frame.holds (t+1) (child e z x b c s factor) x' y' b')
    (site : (Event.path k x).site t = (Event.path k x').site t) :
    requirement e z q c x' y' b' := by
  obtain ⟨parent,hy,tr⟩ := h
  obtain ⟨dem,action⟩ := caseRecover p.1 pos parent
    (pinsSub (x:=x) (t:=t) (k:=k) c hy) tr
  have dir := (caseJoin p p).1.2.trans parent.2.symm
  exact ⟨dem,recoverChoice site dir action p.2
    (H:=z.lanes e.waiting u.H e.activeSet t) hy⟩

#print axioms childHit
#print axioms childRecover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
