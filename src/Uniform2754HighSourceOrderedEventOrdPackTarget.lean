import Uniform2754HighSourceOrderedEventOrdPackData
import Uniform2754HighSourceOrderedEventOrdPackPay
import Uniform2754HighSourceOrderedEventOrdTargetAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed

variable (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) (m n : ℕ)

def weights (u : WordIndex b) := winCount (wordDigits b u) (wordDigits b)

theorem weights_le (u : WordIndex b) (T : Days) :
    weights b u T ≤ Fintype.card (WordIndex b) := by
  unfold weights winCount
  exact card_le_univ _

def radix (W m n : ℕ) := (W*2048^4)^(m+n)+1

def rowData (u : WordIndex b) : PairData :=
  data k (4*b.val) p S (weights b u) (weights_le b u) m n
    (radix (Fintype.card (WordIndex b)) m n) (Nat.lt_succ_self _)

theorem row_pay (hn : 15 ≤ m+n) (F : ℕ → ℚ) (u : WordIndex b) :
    winPay k (4*b.val) p S m n (targetKey b u) (targetKey b u) F =
      (rowData k b p S m n u).pay F :=
  PairData.pay_eq (P := rowData k b p S m n u)
    (data_fits k (4*b.val) p S (weights b u) (weights_le b u) m n _ (Nat.lt_succ_self _))
    hn F

#print axioms row_pay
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
