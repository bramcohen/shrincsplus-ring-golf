import Uniform2754TransportQueueSiteRepeat
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K) (T : Table) (base : Base)
  (p : K → Policy) (h : w.Won T base p) (s : Schedule w (w.winners T base p h))

def runSetup := w.study T base p h s (fallback T base)

theorem visit_stable (f : Visit w) (hf : f.stopped T base ∈ s.loss)
    {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.build (accepted (w.winners T base p h)) (w.runSetup T base p h s)).excluded)
    (obs : w.observes (accepted (w.winners T base p h)) (w.runSetup T base p h s) x U) :
    f.Stable T U base := by
  let t := w.winners T base p h
  let a := accepted t
  let u := w.runSetup T base p h s
  apply f.stable_of
  intro y sub
  refine w.transfer a u T U base f.loc y f.separate (fun _ => rfl) rfl ?_ hx
    (w.observed_start T base p h s (fallback T base)) obs
  intro r hr
  change r ∈ w.requests a (s.setup base (fallback T base)
      (w.answers T base p h s (fallback T base))) _
  rw [s.eq]
  apply s.order.mem_iff.mpr
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨f.stopped T base,hf,by rw [f.exact_reads]; exact sub hr⟩)

def failed (fs : List (Visit w)) := fs.map (fun f => f.stopped T base)

omit [Fintype K] [DecidableEq K] in
theorem visits_same (fs : List (Visit w)) (U : Table)
    (stable : ∀ f ∈ fs, f.Stable T U base) :
    (w.failed U base fs).flatMap (fun f => f.reads w) =
      (w.failed T base fs).flatMap (fun f => f.reads w) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [failed,List.map_cons,List.flatMap_cons,Visit.exact_reads]
    rw [(stable f (by simp)).1]
    exact congrArg (List.append _) (ih (fun g hg => stable g (List.mem_cons_of_mem _ hg)))

omit [Fintype K] [DecidableEq K] in
theorem batches_same (U : Table) (hu : w.Won U base p)
    (eq : ∀ k, (w.trial U base p k).final = (w.trial T base p k).final) :
    w.batch (w.winners U base p hu) = w.batch (w.winners T base p h) := by
  funext k
  exact congrArg (w.issued k) (eq k)

/-- Every repeated visit can retain the same interleaving. Full failed attempts
also retain their final queues, duplicate outcome and owner responses. -/
theorem replay_all (fs : List (Visit w)) (hf : s.loss = w.failed T base fs)
    {x : K × Coord → Label} {U : Table}
    (hx : x ∈ box (w.build (accepted (w.winners T base p h)) (w.runSetup T base p h s)).excluded)
    (obs : w.observes (accepted (w.winners T base p h)) (w.runSetup T base p h s) x U) :
    (∀ f ∈ fs, f.Stable T U base) ∧
    (∀ k, (w.trial U base p k).final = (w.trial T base p k).final) ∧
    ∃ hu : w.Won U base p, s.reads.Perm
      (w.script (w.winners U base p hu) s.again (w.failed U base fs)) := by
  have stable (f : Visit w) (hm : f ∈ fs) : f.Stable T U base :=
    w.visit_stable T base p h s f
      (by rw [hf]; exact List.mem_map.mpr ⟨f,hm,rfl⟩) hx obs
  obtain ⟨running,hu⟩ := w.same_run T base p h s (fallback T base) hx obs
  refine ⟨stable,running,hu,?_⟩
  unfold script
  rw [w.batches_same T base p h U hu running,w.visits_same T base fs U stable,←hf]
  exact s.order

set_option linter.constructorNameAsVariable false in
theorem combined_law (fs : List (Visit w)) (hf : s.loss = w.failed T base fs)
    {x : K × Coord → Label}
    (hx : x ∈ box (w.build (accepted (w.winners T base p h)) (w.runSetup T base p h s)).excluded) :
    let a := accepted (w.winners T base p h)
    let u := w.runSetup T base p h s
    (Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j)) ∧
    (∀ U ∈ w.part a u x, (∀ f ∈ fs, f.Stable T U base) ∧
      (∀ k, (w.trial U base p k).final = (w.trial T base p k).final) ∧
      ∃ hu : w.Won U base p, s.reads.Perm
        (w.script (w.winners U base p hu) s.again (w.failed U base fs))) := by
  intro a u
  refine ⟨w.observed_search_law T base p h s (fallback T base) hx,?_⟩
  intro U hU
  rw [part,Finset.mem_filter] at hU
  exact w.replay_all T base p h s fs hf hx hU.2

#print axioms combined_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
