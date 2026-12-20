import Uniform2754HighSourceOrderedEventOrdSourceGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem reorder {m : ℕ} (f : Fin m → Marker.Schedule) (e : Equiv.Perm (Fin m)) :
    (List.ofFn f).Perm (List.ofFn (fun i => f (e i))) := by
  have hp : (List.finRange m).Perm ((List.finRange m).map e) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange m)
      ((List.nodup_finRange m).map e.injective)).mpr
    intro i
    exact ⟨fun _ => List.mem_map.mpr ⟨e.symm i,by simp,e.apply_symm_apply i⟩,fun _ => by simp⟩
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  simpa only [List.map_map,Function.comp_def] using hp.map f

#print axioms reorder
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
