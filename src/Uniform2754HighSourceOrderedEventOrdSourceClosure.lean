import Uniform2754HighSourceOrderedEventOrdSourceAll
import Uniform2754HighSourceOrderedEventOrdSourcePlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem audited_bound {charges : ℕ} (plans : Code.Plans charges)
    (ha : Code.Plans.Audited plans)
    {age G tc r g v q j : ℕ} (hl : 2 ≤ G) (hu : G ≤ 7) (he : age < G)
    (ht : 2^G ≤ tc) (ht' : tc < 2^G+2^G) (hr : r ≤ 2^age)
    (hg : g < age+10) (hv : Compatible tc G g v) (hj : j < 26)
    (hc : chargeTest q (Code.field charges 96 j)) (depth : ℕ) :
    min 1 (siblingCost age g v (1024+r) (charge (4*(q:ℚ)/2048) depth)) ≤
      (Code.Plans.price plans ⟨age,1024+r,tc,G⟩ g j : ℚ)/2^48 := by
  have hs := ha age G hl hu he tc ht ht' r hr g hg
  exact plan_bound ⟨age,1024+r,tc,G⟩ plans (show age ≤ 6 by omega) hg he hv hj hc hs depth

#print axioms audited_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
