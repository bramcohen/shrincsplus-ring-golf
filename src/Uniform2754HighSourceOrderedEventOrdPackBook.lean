import Uniform2754HighSourceOrderedEventOrdPackTarget
import Uniform2754HighSourceOrderedEventOrdMarkerUnit

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (b : Fin 11) (p : Phase) (m n : ℕ) (fee : Fin 4 → ℚ)

def table (S : Res) (j : ℕ) :=
  avg (fun u => (rowData k b p (forcedMask p S) m n u).pay (Marker.single j) *
    multiplier p (fun _ => false) fee S)

theorem table_eq_free (hn : 15 ≤ m+n) (S : Res) (j : ℕ) :
    table k b p m n fee S j = Marker.free k b p m n fee S j := by
  rw [table,Marker.free,←avg_targets]
  apply congrArg avg
  funext u
  rw [row_pay k b p _ m n hn]

#print axioms table_eq_free
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
