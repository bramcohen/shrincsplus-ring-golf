import Uniform2754LightLoadReceipts
import Uniform2754LightInitCounts

/-! UNTESTED. `receiptCheck` reads its schedule only at loads three through twenty eight: changes outside that range do not affect the result, so
initial, early and late cap schedules can be stored independently. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. Schedules agreeing on loads three through twenty eight have the same `receiptCheck`. -/
theorem receiptCheck_congr (c c' : Nat → Nat) (h : ∀ q, 3 ≤ q → q ≤ 28 → c q = c' q) :
    receiptCheck c = receiptCheck c' := by
  unfold receiptCheck
  have e : sumTo (fun j => c (3+j+1)) 25 = sumTo (fun j => c' (3+j+1)) 25 :=
    Uniform2754.LightPriceDigits.sumTo_congr_lt _ _ 25 (fun j hj => h (3+j+1) (by omega) (by omega))
  rw [e, h 3 (Nat.le_refl _) (by omega)]

/-- UNTESTED. The schedule stitched from independently stored parts, a value at load three, early loads below `m` and late loads from `m` on,
gives the same check as one schedule that agrees with each part on its own range. -/
theorem receiptCheck_stitch (c e l : Nat → Nat) (m : Nat) (he : ∀ q, 3 ≤ q → q < m → c q = e q)
    (hl : ∀ q, m ≤ q → q ≤ 28 → c q = l q) :
    receiptCheck c = receiptCheck (fun q => if q < m then e q else l q) := by
  apply receiptCheck_congr
  intro q h3 h28
  by_cases hq : q < m
  · rw [if_pos hq]; exact he q h3 hq
  · rw [if_neg hq]; exact hl q (by omega) h28

#print axioms receiptCheck_congr
#print axioms receiptCheck_stitch
end Uniform2754.LightNumericBill
