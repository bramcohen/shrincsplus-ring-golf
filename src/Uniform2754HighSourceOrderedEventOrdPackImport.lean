import Uniform2754HighSourceOrderedEventOrdPackCertificate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

theorem of_checks {a h p s labels L book counts m n scale R word : ℕ}
    (hl : 0 < L) (hv : defects a h p s labels L book = 0)
    (hc : counts = census labels L (_root_.Alias29.FastRows.radix a))
    (hr : compress a m n (slotBits (m+n)) counts book L scale 1 < R ∧
      compress a m n (slotBits (m+n)) counts book L scale R = word) :
    Certified a h p s m n scale R word :=
  ⟨⟨h,p,s,labels,L,book,counts⟩,rfl,rfl,rfl,⟨hl,hv,hc⟩,⟨hr.1,hr.2⟩⟩

#print axioms of_checks
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
