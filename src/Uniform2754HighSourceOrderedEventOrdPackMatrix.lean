import Uniform2754HighSourceOrderedEventOrdPackWidth
import Uniform2754HighSourceOrderedEventOrdPackWindow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
open Marker

def entries (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
    (q m : ℕ) : Marker.Matrix := fun c S j =>
  let t := freeSlots p q m c
  if 16 ≤ c then packedFree k b none S q 0 (2^slotBits q) fee j
  else Plan.factor ⟨p,(fun _ => false),fee,0,(fun _ => 0),q⟩ t *
    packedFree k b p S c (t-c) (2^slotBits t) fee j

theorem entries_eq (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
    {q m : ℕ} (hq : 29 ≤ q) (hm : m ≤ 8) (c : ℕ) (S : Res) (j : ℕ) :
    entries k b p fee q m c S j = Marker.kernel k b p fee q m c S j := by
  unfold entries Marker.kernel
  dsimp only
  split
  · exact packed_free_eq k b none S q 0 _ (enough b q 0) (by omega) fee j
  let t := freeSlots p q m c
  have ht : 15 ≤ t := by unfold t freeSlots; split <;> omega
  have he : c + (t-c) = t := by omega
  have hc : poolBase b c (t-c) ≤ 2^slotBits t := by
    simpa only [he] using enough b c (t-c)
  rw [packed_free_eq k b p S c (t-c) _ hc (by omega)]

#print axioms entries_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
