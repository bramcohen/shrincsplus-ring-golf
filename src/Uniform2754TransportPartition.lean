import Uniform2754TransportCenter
import Uniform2754TransportEnvironment
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base) (T U : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete b T d z n out choose) (h : w.Complete b U d z n out choose)
    (again : List K) (fs : List (Visit w)) {x : K × Coord → Label}

set_option linter.constructorNameAsVariable false in
theorem self_member :
    T ∈ w.historyEvent b T d g again fs := by
  rw [historyEvent,event,mem_biUnion]
  refine ⟨_,admitted _,?_⟩
  simp only [part,mem_filter,mem_univ,true_and]
  exact w.observed_start T b _ (w.projected_win b T d g) (w.history b T d g again fs) (fallback T b)

set_option linter.constructorNameAsVariable false in
theorem member_center (mem : U ∈ w.historyEvent b T d g again fs) :
    ∃ hc : w.Complete b U d z n out choose,
      w.historyEvent b T d g again fs = w.historyEvent b U d hc again fs ∧
      (∀ y, w.historyPart b T d g again fs y = w.historyPart b U d hc again fs y) ∧
      (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded =
      (w.build (w.menus b U d hc) (w.summary b U d hc again fs)).excluded := by
  rw [historyEvent,event,mem_biUnion] at mem
  obtain ⟨y,hy,hu⟩ := mem
  have e := w.history_center b T U d g again fs (x:=y) hy
  rw [historyPart,part,mem_filter] at e
  rw [part,mem_filter] at hu
  obtain ⟨hc,hp,he⟩ := e hu
  refine ⟨hc,he,hp,?_⟩
  apply w.history_excluded b T U d g hc again fs (x:=y)
  rw [historyPart,part,mem_filter]
  exact hu

set_option linter.constructorNameAsVariable false in
theorem event_identical {V : Table} {other : Cursor K A}
    (hv : w.Complete b V d z n other choose)
    (u1 : U ∈ w.historyEvent b T d g again fs)
    (u2 : U ∈ w.historyEvent b V d hv again fs) :
    out = other ∧ w.historyEvent b T d g again fs = w.historyEvent b V d hv again fs ∧
    (∀ y, w.historyPart b T d g again fs y = w.historyPart b V d hv again fs y) ∧
    (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded =
      (w.build (w.menus b V d hv) (w.summary b V d hv again fs)).excluded := by
  obtain ⟨p,e,f,k⟩ := w.member_center b T U d g again fs u1
  obtain ⟨q,e',f',k'⟩ := w.member_center b V U d hv again fs u2
  have eq := Option.some.inj (p.run.symm.trans q.run)
  subst other
  exact ⟨rfl,e.trans e'.symm,fun y => (f y).trans (f' y).symm,k.trans k'.symm⟩

#print axioms self_member
#print axioms member_center
#print axioms event_identical
end
end Uniform2754.Menu.Transport.QueueSite.Layout
