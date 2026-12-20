import Uniform2754HighSourceOrderedEventOrdBillPhase
import Uniform2754HighSourceOrderedEventOrdBillWeight

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
variable {D : ℕ} (I : Invoice D) (p : Phase) (q m : ℕ)

theorem feeWeight_eq (fee : ℕ → ℕ) (he : ∀ d : Fin 4, fee d.val = I.fees d)
    (b : Bool) (c i : ℕ) :
    feeWeight I.F fee (phaseCode p) q m b c i = weight I p q m b c i := by
  have h := factor_eq I.F I.fees fee he p c i
  simp only [feeWeight,signedFee,power_eq,weight,priceSides,Fin.prod_univ_four,signed]
  rw [←h 0,←h 1,←h 2,←h 3]
  rfl

theorem size_eq (c : ℕ) :
    I.size p q m c = size D I.rates.length I.t I.F (phaseCode p) q m c * I.Z := by
  rw [size,power_eq]
  rfl

#print axioms feeWeight_eq
#print axioms size_eq
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
