import Uniform2754HighSourceOrderedEventOrdMarkerCoefficients
import Uniform2754HighSourceOrderedEventOrdMarkerPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
  (q m c : ℕ) (v : ℕ → ℚ)

def entry (S : Res) (n : ℕ) :=
  let t := freeSlots p q m c
  if 16 ≤ c then coefficient k b none q 0 fee v S n
  else Plan.factor ⟨p,(fun _ => false),fee,0,v,q⟩ t *
    coefficient k b p c (t-c) fee v S n

theorem amount_expand :
    amount k b p fee q m c v =
    ∑ S, basis (filterDays S p) (entry k b p fee q m c v S) := by
  funext x n
  simp only [amount,Plan.price,Finset.sum_apply]
  by_cases h : 16 ≤ c
  · simpa only [basis,entry,if_pos h] using target_expand k b none q 0 fee v p x n
  rw [if_neg h,target_expand,mul_sum]
  apply sum_congr rfl
  intro S _
  simp only [Plan.factor,basis,entry,if_neg h]
  ring

def Block.signed (B : Block) :=
  ∑ S, feeProduct (filterDays S p) B.fees [0,1,2,3] *
    reduce (filterDays S p) (entry k b p fee q m c v S) B.rates 0

theorem Block.signed_eq (B : Block) :
    B.weight (amount k b p fee q m c v) = B.signed k b p fee q m c v := by
  rw [amount_expand,weight_sum]
  exact sum_congr rfl (fun _ _ => basis_price _ _ _)

#print axioms Block.signed_eq
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
