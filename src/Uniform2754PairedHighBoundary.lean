import Uniform2754PairedHighBoundaryWidth16
import Uniform2754PairedHighBoundaryWidth32
import Uniform2754PairedHighBoundaryWidth64
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Paired _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 550000

def WideMiddle := ∀ k : Fin 3, hits (g1 (Event.width k)) (z1 (Event.width k)) = true
theorem finalWide (h : WideMiddle) : WideChecks := by
  intro k
  rw [← boundaryEq _ (h k)]
  fin_cases k
  · exact width16
  · exact width32
  · exact width64
#print axioms finalWide
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
