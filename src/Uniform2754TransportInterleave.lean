import Uniform2754TransportAdaptive
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {K A : Type}
structure Driver (K A : Type) where
 next : A → Option K
 advance : A → K → Event → Option Label → A
structure Cursor (K A : Type) where
 state : A
 queues : K → State
 order : List (K × Event)
def initial (z : A) : Cursor K A := ⟨z,fun _ => start,[]⟩
variable (w : Layout K) (base : Base) (T : Table) (d : Driver K A)
def returned (k : K) : Event → Option Label
 | .offer v => some (w.delivered base T k v)
 | _ => none
variable [DecidableEq K]
def move (c : Cursor K A) (k : K) (e : Event) : Cursor K A :=
 ⟨d.advance c.state k e (w.returned base T k e),
  Function.update c.queues k ((c.queues k).apply e),c.order ++ [(k,e)]⟩
def drive : ℕ → Cursor K A → Option (Cursor K A)
 | 0,c => some c
 | n+1,c =>
   match d.next c.state with
   | none => some c
   | some k =>
     match (c.queues k).next with
     | none => none
     | some e =>
       if (w.chains T base k).Clean ((c.queues k).apply e) then
        drive n (w.move base T d c k e)
       else none
variable [Fintype K] (p : K → Policy) (h : w.Won T base p)
 (s : Schedule w (w.winners T base p h)) (fallback : Field → Half → Label)
end
end Uniform2754.Menu.Transport.QueueSite.Layout
