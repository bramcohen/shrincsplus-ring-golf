import Uniform2754HighSourceOrderedEventOrdBillMatrix
import Uniform2754HighSourceOrderedEventOrdPackCensus
import Uniform2754HighSourceOrderedEventOrdPackRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

theorem column_eq (R w B : ℕ) (up : Bool) (n : ℕ) :
    column R w B up n =
      vector B 17 (fun j => (w / R^j % R + up.toNat) * n) := by
  have he : column R w B up n = expand R w B up * n := by
    unfold column
    split
    next h => simp [h]
    rfl
  rw [he,expand,Raw.acc_sum,vector,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm]

theorem extend_eq (m B : ℕ) (tail : ℕ → ℕ) :
    extend m B tail =
      vector B (m+16+1) (reverseTail m 16 tail) := by
  rw [extend,Raw.acc_sum,vector]
  rfl

#print axioms column_eq
#print axioms extend_eq
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
