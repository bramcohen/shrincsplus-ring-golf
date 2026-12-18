import Uniform2754HighSourceOwnerPath
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Fin 3} {x : Ticket} {i j : ℕ} {u : Site} {t : Fin 46} {a y z : Ticket}
variable {out : Bool} {cut : ℕ}
theorem resumed (e : bridge t cut out a y z) :
    holds t cut (resume t out y z) a := by
  unfold resume
  rw [e.2.1,Bool.not_not]
  have v := e.2.2
  split <;> split at v <;> first | assumption | contradiction

theorem futureBit (e : bridge t cut out a y z) {d : ℕ} (lt : t.val<d) (last : d<46) :
    Event.turn (resume t out y z) d=Event.turn a d :=
  (resumed e).1 ⟨d,last⟩ lt

theorem laterRank (ts : t.val=i+1+j) (hj : j≤9)
    (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t (pivot k x t out u) out a y z)
    {d : ℕ} (lt : t.val<d)
    (sent : Sibling (Event.path k a) d=Sibling (Event.path k x) d) :
    Event.digits (resume t out y z) d=Event.digits a d := by
  have apart : u≠(Event.path k x).site t.val := ts.symm ▸ apartSite k x i j hj hit
  rw [resume,e.2.1,Bool.not_not]
  exact activeDigit k x t out u atSite apart e d lt sent

def transferredEnd (k : Fin 3) (x : Ticket) (i j : ℕ) (u : Site) (t : Fin 46)
    (y z : Ticket) : Contacts.End :=
  let r := resume t ((firstFrame k x i).turnBit false) y z
  ⟨walk (nextSite k x i j u t y) r (t.val+1) (44-(t.val+1)),
    Event.turn r 44,Event.turn r 45,Event.last r⟩

theorem guardEnd (early : t.val<44)
    (atSite : (Event.path k a).site t.val=u)
    (hit : (firstFrame k x i).atSite j u (1024+size j))
    (e : bridge t cut ((firstFrame k x i).turnBit false) a y z) :
    transferredEnd k x i j u t y z=Event.terminal k a := by
  have p := ownerPath atSite hit e (44-(t.val+1)) (by omega)
  rw [show t.val+1+(44-(t.val+1))=44 by omega] at p
  let r := resume t ((firstFrame k x i).turnBit false) y z
  have m : (splitRanks r.2).2=(splitRanks a.2).2 := (resumed e).2.2
  have l : Event.last r=Event.last a := by unfold Event.last;rw [m]
  change Contacts.End.mk _ (Event.turn r 44) (Event.turn r 45) (Event.last r)=_
  rw [←p,futureBit e early (by decide),futureBit e (by omega : t.val<45) (by decide),l]
  rfl
#print axioms laterRank
#print axioms guardEnd
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
