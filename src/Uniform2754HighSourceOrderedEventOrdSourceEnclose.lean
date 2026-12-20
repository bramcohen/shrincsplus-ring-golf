import Uniform2754HighSourceOrderedEventOrdSourceBudget
import Uniform2754HighSourceOrderedEventOrdSourcePayment
import Uniform2754HighSourceOrderedEventOrdIntegerRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def realized (v x k : ℕ) : Marker.Rate where
  resolve := likelihood v x k false
  arrive := likelihood v x k true
  low := likelihood v x k true
  resolve_nn := by unfold likelihood; positivity
  low_nn := by unfold likelihood; positivity
  ordered := le_rfl
  budget := budget v x k

/-- Arrival need not be monotone in the continuation. The zero lower rate
makes the grouped comparison valid for each compatible target bit. -/
theorem enclose {tc G g v : ℕ} (hc : Compatible tc G g v)
    (x k : ℕ) (hk : k ≤ 10) (u : Units (2^48)) (hz : u.low = 0)
    (ha : payment tc G g x k false ≤ u.resolve)
    (hb : payment tc G g x k true ≤ u.arrive) :
    (realized v x k).Encloses (u.rate (by decide)) := by
  refine ⟨(payment_bound hc x k hk false).trans ?_,
    (payment_bound hc x k hk true).trans ?_,?_⟩
  · simp only [Units.rate,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)
  · simp only [Units.rate,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)
  · simpa only [Units.rate,hz,Nat.cast_zero,zero_div] using (realized v x k).low_nn

#print axioms enclose
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
