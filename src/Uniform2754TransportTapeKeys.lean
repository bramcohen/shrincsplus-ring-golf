import Uniform2754TransportTapeSlots
import Uniform2754TransportQueueSiteInputs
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
theorem history_match (reads : w.Reads (w.menus b T d g) (w.summary b T d g again fs) x U) :
    MatchSlots (w.menus b T d g) (w.menus b U d h) := by
  refine ⟨fun k => (w.menu_low b U d h k).trans (w.menu_low b T d g k).symm,
    fun _ => rfl,w.history_losses b T U d g h again fs reads,?_⟩
  intro k l p hp
  exact (w.transformed_h _ _ x U reads k l p hp 0).symm

set_option linter.constructorNameAsVariable false in
theorem history_keys (hx : x ∈ box (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded)
    (obs : w.observes (w.menus b T d g) (w.summary b T d g again fs) x U)
    (m : MatchSlots (w.menus b T d g) (w.menus b U d h)) :
    w.TapeKeys (w.menus b T d g) (w.menus b U d h) (w.summary b T d g again fs)
      (w.summary b U d h again fs) (w.transcript b T (out:=out) again fs) := by
  let s := w.history b T d g again fs
  let win := w.projected_win b T d g
  intro y r hr
  rcases List.mem_append.mp (s.order.mem_iff.mp hr) with hi | hi
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hi
    exact slot_batch (w.menus b U d h) y w (w.summary b T d g again fs) (w.summary b U d h again fs) (w.winners T b _ win) m rfl k hk
  · obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hi
    have hm : v ∈ s.loss := hv
    change v ∈ fs.map _ at hv
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hv
    rw [f.exact_reads] at hv'
    have phys := Inputs.physical T U b w _ win s f hm (x:=x) hx obs r hv'
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hv')
    rw [w.ext_key _ _ T b f.loc f.separate (fun _ => rfl) rfl y e he,
      w.ext_key _ _ U b f.loc f.separate (fun _ => rfl) rfl y e he]
    exact congrArg Fin.val phys.1.symm

#print axioms history_keys
end
end Uniform2754.Menu.Transport.QueueSite.Layout
