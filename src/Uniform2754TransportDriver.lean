import Uniform2754TransportProject
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (base : Base) (T : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete base T d z n out choose)
    (s : Schedule w (w.winners T base _ (w.projected_win base T d g)))
    (fallback : Field → Half → Label)

set_option linter.constructorNameAsVariable false in
theorem driver_law {x : K × Coord → Label}
    (hx : x ∈ box (w.reference T base _ (w.projected_win base T d g) s fallback).t.excluded) :
    let p := w.policies base T d g
    let h := w.projected_win base T d g
    let a := accepted (w.winners T base p h)
    let u := w.study T base p h s fallback
    (Slice.prob (w.part a u x) / Slice.prob (w.event a u) =
      ∏ j, mass (x j) / norm ((w.build a u).excluded j)) ∧
    (∀ U ∈ w.part a u x, w.Complete base U d z n out choose) := by
  intro p h a u
  refine ⟨w.observed_search_law T base p h s fallback hx,?_⟩
  intro U hu
  rw [part,Finset.mem_filter] at hu
  refine ⟨?_,g.select⟩
  exact w.interleave base T d p h s fallback hx hu.2 (fun _ => State.initial)
    (fun k => (w.projected base T d g k).symm) g.run

#print axioms driver_law
end
end Uniform2754.Menu.Transport.QueueSite.Layout
