import Uniform2754HighSourceOrderedEventOrdSourceHits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def payment (tc G g x k : ℕ) (arrive : Bool) :=
  if allowed tc G g x (2^k) arrive then 2^(48-(k+arrive.toNat)) else 0

theorem payment_bound {tc G g v : ℕ} (hc : Compatible tc G g v)
    (x k : ℕ) (hk : k ≤ 10) (arrive : Bool) :
    ((hits v x (2^k) arrive).card : ℚ) / 2^(k+arrive.toNat) ≤
      (payment tc G g x k arrive : ℚ) / 2^48 := by
  have hn : 2^k ≤ 2049 := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (by decide)
  have h := hits_le hc x (2^k) hn arrive
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))
  unfold payment
  split
  · have ha : k+arrive.toNat ≤ 48 := by cases arrive <;> simp <;> omega
    rw [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,←pow_add,Nat.sub_add_cancel ha]
  simp

#print axioms payment_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
