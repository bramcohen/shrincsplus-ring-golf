import Uniform2754PairedLowSparseEq
import Uniform2754PairedLowFirst
import Uniform2754PairedLowQuick5W1
import Uniform2754PairedLowQuick5W2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
theorem fifth (k : Fin 3) : LowRow.Upper k 5 (direct k.val 5) := by
 fin_cases k
 · exact JoinedPrices.fifth
 · apply LowRow.byTape _ 8
   rw [←Tape.P1.totalEq]
   exact Tape.quick5W1
 · apply LowRow.byTape _ 8
   rw [←Tape.P1.totalEq]
   exact Tape.quick5W2
#print axioms fifth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
