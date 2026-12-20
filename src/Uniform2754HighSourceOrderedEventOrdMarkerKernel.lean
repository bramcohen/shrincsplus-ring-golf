import Uniform2754HighSourceOrderedEventOrdMarkerUnit
import Uniform2754HighSourceOrderedEventOrdMarkerMatrix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
  (q m c : ℕ)

/-- This table is common to all groups with the same block parameters.
The last two indices specify the selected days and free exit count. -/
def kernel (S : Res) (j : ℕ) :=
  let t := freeSlots p q m c
  if 16 ≤ c then free k b none q 0 fee S j
  else Plan.factor ⟨p,(fun _ => false),fee,0,(fun _ => 0),q⟩ t *
    free k b p c (t-c) fee S j

theorem entry_eq (v : ℕ → ℚ) (S : Res) (i : ℕ) :
    entry k b p fee q m c v S i =
      ∑ j ∈ range 17, kernel k b p fee q m c S j * v (min 16 (i+j)) := by
  by_cases h : 16 ≤ c
  · simp only [entry,kernel,if_pos h,coeff_units]
  simp only [entry,kernel,if_neg h,Plan.factor,coeff_units,mul_sum,mul_assoc]

def Block.contract (v : ℕ → ℚ) (B : Block) :=
  ∑ S, ∑ i ∈ range (B.rates.length+1), B.coeff (filterDays S p) i *
    ∑ j ∈ range 17, kernel k b p fee q m c S j * v (min 16 (i+j))

theorem Block.contract_eq (v : ℕ → ℚ) (B : Block) :
    B.weight (amount k b p fee q m c v) = B.contract k b p fee q m c v := by
  rw [Block.matrix_eq]
  simp only [matrix,contract,entry_eq]

#print axioms Block.contract_eq
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
