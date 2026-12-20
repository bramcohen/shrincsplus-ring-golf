import Uniform2754HighSourceOrderedEventOrdPackCommon

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) (m n B : ℕ)

theorem common_at (hB : poolBase b m n ≤ B) :
    Uniform (rowData k b p S m n) m n (den b) B := by
  have h := common k b p S m n
  exact ⟨h.left,h.right,h.scale,h.bound.trans_le hB⟩

def packedFree (fee : Fin 4 → ℚ) (j : ℕ) :=
  pooled (rowData k b p (forcedMask p S) m n) m n (den b) B (Marker.single j) *
    multiplier p (fun _ => false) fee S / Fintype.card (WordIndex b)

theorem packed_free_eq (hB : poolBase b m n ≤ B) (h : 15 ≤ m+n) (fee : Fin 4 → ℚ) (j : ℕ) :
    packedFree k b p S m n B fee j = Marker.free k b p m n fee S j := by
  rw [←table_eq_free _ _ _ _ _ _ h]
  unfold table avg packedFree
  rw [←sum_mul,sum_pooled _ _ _ _ _ (common_at k b p _ m n B hB) h]

#print axioms packed_free_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
