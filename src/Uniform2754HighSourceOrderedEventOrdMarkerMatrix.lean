import Uniform2754HighSourceOrderedEventOrdMarkerPolynomial
import Uniform2754HighSourceOrderedEventOrdMarkerSigned

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
  (q m c : ℕ) (v : ℕ → ℚ)

def Block.coeff (B : Block) (S : Res) (i : ℕ) :=
  feeProduct S B.fees [0,1,2,3] * polynomial S B.rates i

def Block.matrix (B : Block) :=
  ∑ S, ∑ i ∈ range (B.rates.length+1),
    B.coeff (filterDays S p) i * entry k b p fee q m c v S i

theorem Block.matrix_eq (B : Block) :
    B.weight (amount k b p fee q m c v) = B.matrix k b p fee q m c v := by
  rw [Block.signed_eq,Block.matrix,Block.signed]
  apply sum_congr rfl
  intro S _
  rw [apply_poly,mul_sum]
  simp only [coeff,zero_add,mul_assoc]

#print axioms Block.matrix_eq
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
