import Uniform2754TransportTapeKeys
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
theorem history_center (hx : x ∈ box (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded)
    (mem : U ∈ w.historyPart b T d g again fs x) :
    ∃ hc : w.Complete b U d z n out choose,
      (∀ y, w.historyPart b T d g again fs y = w.historyPart b U d hc again fs y) ∧
      w.historyEvent b T d g again fs = w.historyEvent b U d hc again fs := by
  have hh := (w.history_law b T d g again fs (x:=x) hx).2 U
  simp only [historyPart,part,mem_filter] at hh mem
  obtain ⟨hc,_,tape⟩ := hh mem
  refine ⟨hc,?_⟩
  let a := w.menus b T d g
  let c := w.menus b U d hc
  let s := w.summary b T d g again fs
  let t := w.summary b U d hc again fs
  let rs := w.transcript b T (out:=out) again fs
  have obs : w.observes a s x U := by
    exact mem.2
  have reads : w.Reads a s x U := by
    apply w.history_reads b T U d g again fs (x:=x)
    rw [historyPart,part,mem_filter]
    exact mem
  have m := w.history_match b T U d g hc again fs reads
  have ps : Plays s rs := ⟨rfl,rfl,rfl⟩
  have pt : Plays t rs := by
    change Plays t (w.transcript b T (out:=out) again fs)
    rw [←tape]
    exact ⟨rfl,rfl,rfl⟩
  have cover (j) : w.addr a j ∈ rs := by
    let q := w.history b T d g again fs
    exact q.order.mem_iff.mpr (w.covers_script _ _ _ _ (chosen_examined a j))
  have key := w.history_keys b T U d g hc again fs hx obs m
  have sel := w.history_selected b T U d g hc again fs reads
  have parts := w.tape_part a c s t rs ps pt key (slot_addr a c m w) cover hx sel U obs rfl
  refine ⟨parts,?_⟩
  change (box (w.build a s).excluded).biUnion (w.part a s) =
    (box (w.build c t).excluded).biUnion (w.part c t)
  have exc : (w.build a s).excluded = (w.build c t).excluded := fixed a m.loss
  rw [exc,funext parts]

#print axioms history_center
end
end Uniform2754.Menu.Transport.QueueSite.Layout
