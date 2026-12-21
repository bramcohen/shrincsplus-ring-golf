import Uniform2754IncompleteD1RecoverTurn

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

theorem caseJoin (p : requirement e z q c x y b) (p' : requirement e z q c x' y' b') :
    parentTurn u.P t z.parent x' ∧ history (z.lanes e.waiting u.H e.activeSet t) y' ∧
    agrees (t+1) b b' := by
  obtain ⟨_,⟨_,_,ab⟩,eq⟩ := p.1
  obtain ⟨_,⟨hx,hy,ab'⟩,eq'⟩ := p'.1
  have bit : Event.turn x t = Event.turn x' t := by
    rw [←parentBit e.activeSet e.waiting x y t,←parentBit e.activeSet e.waiting x' y' t,eq,eq']
  have ok := realized_hit e.pending hx hy
  rw [eq'] at ok
  exact ⟨ok.1,ok.2,extendAgrees ab ab' (sameAction bit p.2 p'.2)⟩

theorem caseRecover (p : caseDemand e q z x y b)
    (pos : 0 < q b' x' y') (parent : parentTurn u.P t z.parent x')
    (lanes : history (z.lanes e.waiting u.H e.activeSet t) y')
    (tr : agrees (t+1) b b') :
    caseDemand e q z x' y' b' ∧ atTime b t = atTime b' t := by
  obtain ⟨_,⟨_,_,ab⟩,eq⟩ := p
  subst z
  have bit := parent.2.trans (parentBit _ _ _ _ _)
  obtain ⟨hy,turn⟩ := recoverTurn e.pending bit lanes
  obtain ⟨ab',action⟩ := nextAgrees ab tr
  exact ⟨⟨pos,⟨parent.1,hy,ab'⟩,turn⟩,action⟩

#print axioms caseJoin
#print axioms caseRecover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
