import Uniform2754OrdinaryHistoryBridge
import Uniform2754OrdinaryHistoryPrefix
import Uniform2754OrdinaryGapLimits

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
variable {n q z : ℕ}

/-- Joint prefix and last-twelve recurrence, without an all-rosters price or
    a separate projection/table hypothesis. -/
theorem priced (k : Fin 3) (d : Fin 4) (hq : n ≤ q) (v : Wave.valid q z)
    {T : ℕ → ℕ → ℚ} (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    (policy : Policy (Fin n) q z) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      raw (Event.width k) 7 d (cost (Event.width k) T policy) := by
  refine replay k n 7 d _ (costNN _ _ _) ?_
  intro a
  exact bridge (widthOK k) a.1.isLt hq v cap policy d

def proposed (k : Fin 3) (n : ℕ) (d : Fin 4) : ℚ :=
  let u := Event.width k
  let policy := cheaper u table8 (simple (Fin n) n (Ordinary2754.cap n))
  Load.unitCap k * raw u 7 d (cost u table8 policy)

theorem physical (k : Fin 3) (d : Fin 4) (lo : 3 ≤ n) (hi : n ≤ 28) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ proposed k n d :=
  priced k d le_rfl (Ordinary2754.forecast n lo hi).limits
    (T:=table8) (fun _ _ _ => le_rfl)
    (cheaper (Event.width k) table8 (simple (Fin n) n (Ordinary2754.cap n)))

#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
