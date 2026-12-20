import Uniform2754HighSourceOrderedEventOrdBillMatch

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
variable {D : ℕ} (A : Page) (I : Invoice D) (p : Phase) (q m : ℕ)

theorem checked (h : Match A I p q m)
    (he : A.rejected I.T I.ceiling (I.size p q m) = 0) (c : ℕ) (hc : c ≤ 16) :
    I.Check p q m c := by
  obtain ⟨hf,hu⟩ := A.row_ok _ _ _ he hc
  rw [charge_eq A I p q m h hc true,charge_eq A I p q m h hc false] at hu
  exact ⟨cap A I p q m h hc hf true,cap A I p q m h hc hf false,hu⟩

#print axioms checked
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
