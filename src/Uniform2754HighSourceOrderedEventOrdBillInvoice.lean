import Uniform2754HighSourceOrderedEventOrdBillReady

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Data
variable (a : Data) {D : ℕ} (I : Invoice D) (p : Phase) (q m : ℕ)

theorem match_page (h : a.Ready I p q m) : Match a.build I p q m := by
  apply match_of_parts I p q m _ h.base
  · exact congrArg (· + 16) h.count
  · exact fun _ hi _ hr => a.left_eq I p q m h hi hr
  exact fun _ hc _ hi b r _ => a.right_eq I p q m h hc hi b r

theorem invoice (h : a.Ready I p q m) (size : ℕ → ℕ)
    (hs : ∀ c ≤ 16, I.size p q m c = size c * I.T)
    (he : a.build.rejected 1 I.ceiling size = 0) :
    ∀ c ≤ 16, I.Check p q m c :=
  cancel _ I p q m (a.match_page I p q m h) size hs he

#print axioms invoice
end Packed.Markers.Bill.Data
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
