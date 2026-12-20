import Uniform2754HighSourceOrderedEventOrdBillProfile
import Uniform2754HighSourceOrderedEventOrdPackImport
import Uniform2754HighSourceOrderedEventOrdBillIndex

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill

theorem Verified.certified {a h p s m n t R w : ℕ}
    (hv : Verified a h p s m n t R w) : Raw.Certified a h p s m n t R w := by
  obtain ⟨labels,L,book,counts,hl,hd,hc,hr⟩ := hv
  exact Raw.of_checks hl hd hc hr

def liftWords (w : ℕ → ℕ → ℕ) : Raw.Words :=
  fun c S => w c (index.symm S).val

theorem lift_mask (w : ℕ → ℕ → ℕ) (c i : ℕ) (hi : i < 16) :
    liftWords w c (mask i) = w c i := by
  change w c (index.symm (index ⟨i,hi⟩)).val = _
  rw [index.symm_apply_apply]

#print axioms lift_mask
#print axioms Verified.certified
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
