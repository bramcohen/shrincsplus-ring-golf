import Uniform2754TransportQueueSiteLaw
import Uniform2754TransportReplayRun
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K) (T : Table) (base : Base)
  (p : K → Policy) (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
  (fallback : Field → Half → Label)

theorem same_run {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded)
    (obs : w.observes (accepted (w.winners T base p h)) (w.study T base p h s fallback) x U) :
    (∀ k, (w.trial U base p k).final = (w.trial T base p k).final) ∧ w.Won U base p := by
  let t := w.winners T base p h
  let u := w.study T base p h s fallback
  have reads := w.observed_reads T base p h s fallback obs
  have ok : ∀ j, (marks (accepted t) j).ok (x j) :=
    ((w.build (accepted t) u).clean x).mpr hx
  have same (k : K) : (w.trial U base p k).final = (w.trial T base p k).final :=
    w.replay_run t u x U reads ok k
  refine ⟨same,?_,?_⟩
  · intro k
    rw [same k]
    exact (w.clean_both t u x U reads ok k _ (t k).valid (List.Subset.refl _)).2
  · intro k
    rw [same k]
    exact h.offered k

set_option linter.constructorNameAsVariable false in
theorem replay_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded) :
    let a := accepted (w.winners T base p h)
    let u := w.study T base p h s fallback
    (Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j)) ∧
    (∀ U ∈ w.part a u x, (∀ k, (w.trial U base p k).final = (w.trial T base p k).final) ∧
      w.Won U base p) := by
  intro a u
  refine ⟨w.observed_search_law T base p h s fallback hx,?_⟩
  intro U hu
  rw [part,Finset.mem_filter] at hu
  exact w.same_run T base p h s fallback hx hu.2

#print axioms replay_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
