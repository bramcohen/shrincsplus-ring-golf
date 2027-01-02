import Uniform2754TransportQueueSiteTrial
import Uniform2754TransportChains
import Uniform2754TransportReplayRun
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
section
variable {K : Type} [Fintype K] (w : Layout K) (T : Table) (base : Base)
  (p : K → Policy) (h : w.Won T base p) (s : Schedule w (w.winners T base p h))
  (fallback : Field → Half → Label)

def study := s.setup base fallback (w.answers T base p h s fallback)

theorem observed_start :
    let a := accepted (w.winners T base p h)
    let u := w.study T base p h s fallback
    w.observes a u (original (w.build a u)) T := by
  intro a u
  exact ⟨w.actual_mark a u T (w.concrete T base p h s fallback _),fun _ _ => rfl⟩

variable [DecidableEq K]
theorem read_log {t : K → Winner} (q : Schedule w t)
    (fixed : Read Half → Label) {o : Output K} (ho : examined (accepted t) o) :
    w.read o ∈ w.logAt (accepted t) (q.setup base fallback fixed) fixed := by
  let u := q.setup base fallback fixed
  let a := accepted t
  let x := original (w.build a u)
  have hx := ((w.build a u).clean x).mpr (admitted _)
  change w.read o ∈ ((w.build a u).trace x).2
  apply logs u.ctrl ((w.build a u).keys x) ((w.build a u).visible x) _ u.fuel u.start []
    (Or.inr (q.covers base fallback fixed x _ ho))
  intro i hi
  rw [List.nil_append] at hi
  exact w.isolated u hx ho (q.valid base fallback fixed x i hi)

theorem observed_reads {x : K × Coord → Label} {U : Table}
    (obs : w.observes (accepted (w.winners T base p h)) (w.study T base p h s fallback) x U) :
    w.Reads (accepted (w.winners T base p h)) (w.study T base p h s fallback) x U := by
  intro o ho
  exact w.changed_read _ x _ (w.concrete T base p h s fallback _)
    (w.observed_start T base p h s fallback) obs ho
    (w.read_log base fallback s _ ho)

theorem observed_search_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base p h s fallback).t.excluded) :
    let a := accepted (w.winners T base p h)
    let u := w.study T base p h s fallback
    Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j) := by
  intro a u
  let f := w.answers T base p h s fallback
  exact w.observed_law a u (fun _ _ => rfl) (s.valid base fallback f _)
    (s.covers base fallback f _) T (w.concrete T base p h s fallback f)
    (fun _ _ => rfl) hx

#print axioms observed_reads
#print axioms observed_search_law
end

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
