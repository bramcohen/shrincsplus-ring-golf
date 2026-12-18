import Uniform2754HighSourceOneWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x : Ticket) (t : Fin 46) (out : Bool) (u : Site)

def pivot :=
  if step u (!out)=Sibling (Event.path k x) t.val then t.val/4+1 else t.val/4

def active (a y z : Ticket) := if Event.turn a t.val=out then z else y

variable {a y z : Ticket}
theorem switchKnown (e : bridge t (pivot k x t out u) out a y z) :
    known t (t.val/4) y a := by
  refine ⟨e.1.1,e.1.2.1,fun j h => e.1.2.2 j ?_⟩
  unfold pivot
  split <;> omega

theorem switchFuture (e : bridge t (pivot k x t out u) out a y z) :
    holds t (pivot k x t out u) (active t out a y z) a := by
  have w := e.2.2
  unfold active
  split <;> split at w <;> first | assumption | contradiction

theorem activeDigit (atSite : (Event.path k a).site t.val=u) (apart : u≠(Event.path k x).site t.val)
    (e : bridge t (pivot k x t out u) out a y z) (d : ℕ) (later : t.val<d)
    (send : Sibling (Event.path k a) d=Sibling (Event.path k x) d) :
    Event.digits (active t out a y z) d=Event.digits a d := by
  by_cases past : pivot k x t out u ≤ d/4
  · exact copyDigit t _ (switchFuture k x t out u e) d past
  have same : t.val/4=d/4 := by unfold pivot at past;split at past <;> omega
  unfold active
  split
  next h =>
    have m : Sibling (Event.path k a) t.val=Sibling (Event.path k x) t.val := by
      unfold pivot at past
      split at past
      next q =>
        change step _ (!(Event.turn a t.val))=_
        rw [atSite,h,q]
      omega
    exact (afterSend k x a t.val d later same m (atSite ▸ apart) send).elim
  next => exact keepDigit t _ out e d (by omega)

theorem onEdge (atSite : (Event.path k a).site t.val=u)
    (e : bridge t (pivot k x t out u) out a y z) (h : Event.turn a t.val=out)
    (send : Sibling (Event.path k a) t.val=Sibling (Event.path k x) t.val) :
    Event.digits y t.val=Event.digits a t.val := by
  apply keepDigit t _ out e
  change step _ (!(Event.turn a t.val))=_ at send
  rw [atSite,h] at send
  simp [pivot,send]
#print axioms activeDigit
#print axioms onEdge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
