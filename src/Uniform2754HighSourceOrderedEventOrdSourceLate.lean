import Uniform2754HighSourceOrderedEventOrdSourceWide
import Uniform2754HighSourceOrderedEventOrdSourceEnclose

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem late_enclose (v x k : ℕ) (hk : 11 ≤ k) (u : Units (2^48))
    (hz : u.low = 0) (ha : 2^38 ≤ u.resolve) (hb : 2^37 ≤ u.arrive) :
    (realized v x k).Encloses (u.rate (by decide)) := by
  refine ⟨(wide_payment v x k hk false).trans ?_,(wide_payment v x k hk true).trans ?_,?_⟩
  · apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity : (0:ℚ) ≤ ↑((2:ℕ)^48)))
    norm_num
  · apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity : (0:ℚ) ≤ ↑((2:ℕ)^48)))
    norm_num
  · simpa only [Units.rate,hz,Nat.cast_zero,zero_div] using (realized v x k).low_nn

#print axioms late_enclose
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
