import Uniform2754TransportQueueSiteTrace
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
set_option maxRecDepth 6000
variable {K : Type} (w : Layout K) (T : Table) (base : Base)
def chains (k : K) : Chains where
 q := w.qchain T base k
 h := w.hchain T base k
structure Policy where
 stop : State → Bool
 fuel : ℕ
 choose : State → Half × Half
variable (p : K → Policy)
def trial (k : K) : Attempt :=
 ⟨w.chains T base k,(p k).stop,(p k).fuel⟩
structure Won : Prop where
 clean : ∀ k, (w.chains T base k).Clean (w.trial T base p k).final
 offered : ∀ k, Event.offer ((p k).choose (w.trial T base p k).final) ∈
  (w.trial T base p k).final.history
def winners (h : w.Won T base p) (k : K) : Winner where
 toAttempt := w.trial T base p k
 clean := h.clean k
 selected := (p k).choose (w.trial T base p k).final
 win := h.offered k
variable [Fintype K]
 (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
 (fallback : Field → Half → Label)
theorem concrete (f : Read Half → Label) :
  w.FromTable (accepted (w.winners T base p h)) (s.setup base fallback f) T :=
 ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
def answers :=
 w.answer (accepted (w.winners T base p h)) (s.setup base fallback (fun _ => (0,0))) T
variable [DecidableEq K]
def reference :=
 s.slice base fallback (w.answers T base p h s fallback)
end
end Uniform2754.Menu.Transport.QueueSite.Layout
