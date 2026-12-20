import Uniform2754HighSourceOrderedEventOrdSourceRetain
import Uniform2754HighSourceOrderedEventOrdMarkerFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem fee_complementary (a : Fees) {f : Value} (h : Complementary f)
    (ds : List (Fin 4)) : Complementary (a.applyDays f ds) := by
  induction ds with
  | nil => exact h
  | cons d ds ih => exact (ih.scale (a.nn d)).add ((ih.pay d).scale (sub_nonneg.mpr (a.le d)))

theorem group_complementary {f : Value} (h : Complementary f) (rs : List Schedule) :
    Complementary (groupPrice f rs) := by
  induction rs with
  | nil => exact h
  | cons r rs ih => exact roll_complementary r ih _ .active

#print axioms fee_complementary
#print axioms group_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
