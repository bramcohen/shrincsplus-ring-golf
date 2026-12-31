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

/-- External limits and the stopping rule are attached to a single owner.
The choice must have actually been offered in that run. -/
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

theorem included :
    let z := w.reference T base p h s fallback
    T ∈ z.cells z.anchor := by
  intro z
  let a := accepted (w.winners T base p h)
  let f := w.answers T base p h s fallback
  let u := s.setup base fallback f
  let cover := w.covered a u (s.valid base fallback f _) (s.covers base fallback f _)
  change T ∈ (w.ownerSlice a u cover).cells (original (w.build a u))
  rw [w.original_iff a u T (w.concrete T base p h s fallback f) cover]
  exact fun _ _ => rfl

theorem search_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded) :
    let z := w.reference T base p h s fallback
    Slice.prob (z.cells x) / Slice.prob ((box z.t.excluded).biUnion z.cells) =
      ∏ j, mass (x j) / norm (z.t.excluded j) := by
  intro z
  exact s.law base fallback (w.answers T base p h s fallback) hx

#print axioms included
#print axioms search_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
-- probe orig032 1231
