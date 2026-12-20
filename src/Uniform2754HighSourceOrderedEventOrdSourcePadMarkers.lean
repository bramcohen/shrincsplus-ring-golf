import Uniform2754HighSourceOrderedEventOrdSourcePadDays
import Uniform2754HighSourceOrderedEventOrdMarkerPerm

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem pad_markers {f : Value} (hf : Marker.Good f) (rs extra : List Schedule)
    (hz : ∀ R ∈ extra, ∀ d, (R d).low = 0) :
    groupPrice f rs ≤ groupPrice f (extra ++ rs) := by
  induction extra with
  | nil => exact le_rfl
  | cons R extra ih =>
    apply (ih (fun U hu => hz U (List.mem_cons_of_mem _ hu))).trans
    exact pad_dates R (hz R List.mem_cons_self) (group_good hf (extra ++ rs))
      (ds := []) (ts := [0,1,2,3]) ⟨[0,1,2,3],rfl⟩

theorem pad_perm {f : Value} (hf : Marker.Good f) (rs extra us : List Schedule)
    (hp : (extra ++ rs).Perm us) (hz : ∀ R ∈ extra, ∀ d, (R d).low = 0) :
    groupPrice f rs ≤ groupPrice f us := by
  rw [←group_perm hp f]
  exact pad_markers hf rs extra hz

#print axioms pad_perm
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
