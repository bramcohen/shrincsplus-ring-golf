import Uniform2754HighSourceOrderedEventOrdMarkerRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker.Rate
variable {r s : Rate}

theorem Encloses.scale_le (h : r.Encloses s) : r.scale ≤ s.scale :=
  add_le_add le_rfl (sub_le_sub h.2.1 h.2.2)

theorem Encloses.active_le (h : r.Encloses s) {a b c : ℚ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    r.active a b c ≤ s.active a b c := by
  have he : s.active a b c - r.active a b c =
      (s.resolve-r.resolve)*(b-a) + (r.low-s.low)*a + (s.arrive-r.arrive)*c := by
    unfold active
    ring
  rw [←sub_nonneg,he]
  exact add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hab))
    (mul_nonneg (sub_nonneg.mpr h.2.2) ha))
    (mul_nonneg (sub_nonneg.mpr h.2.1) hc)

theorem scale_nn (r : Rate) : 0 ≤ r.scale := zero_le_one.trans r.scale_ge

theorem active_total (r : Rate) (v : ℚ) : r.active v v v = r.scale*v := by
  unfold active scale
  ring

#print axioms Encloses.active_le
end Marker.Rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
