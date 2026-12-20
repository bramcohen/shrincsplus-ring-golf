import Uniform2754HighSourceOrderedEventOrdSourcePayment
import Uniform2754HighSourceOrderedEventOrdSourceBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

/-- Each target child consistent with the prefix is covered separately.
The late adjustment can only increase the live arrival rate. -/
theorem realized_arrival_le {tc G g v : ℕ} (hc : Compatible tc G g v)
    (x k : ℕ) (hk : k ≤ 10) (pad : ℕ) :
    likelihood v x k true ≤
      (max pad (payment tc G g x k true) : ℕ) / (2:ℚ)^48 := by
  apply (payment_bound hc x k hk true).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)

theorem realized_resolution_le {tc G g v : ℕ} (hc : Compatible tc G g v)
    (x k : ℕ) (hk : k ≤ 10) (pad : ℕ) :
    likelihood v x k false ≤
      (max pad (payment tc G g x k false) : ℕ) / (2:ℚ)^48 := by
  apply (payment_bound hc x k hk false).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)

#print axioms realized_arrival_le
#print axioms realized_resolution_le
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
