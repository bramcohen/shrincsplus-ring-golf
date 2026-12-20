import Uniform2754HighSourceOrderedEventOrdSourceSupport
import Uniform2754HighSourceOrderedEventOrdSourceSchedule

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem consecutive_mem {a t : ℕ} {ds : List (Fin 4)}
    (hs : consecutive a t ds) {d : Fin 4} (hd : d ∈ ds) :
    t ≤ a+d.val ∧ a+d.val < t+ds.length := by
  induction ds generalizing t with
  | nil => simp at hd
  | cons i is ih =>
    rw [consecutive] at hs
    rw [List.length_cons]
    rcases List.mem_cons.mp hd with he|hm
    · subst i
      omega
    have h := ih hs.2 hm
    omega

#print axioms consecutive_mem
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
