import Uniform2754LightCapBlock
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric `receiptCheck_blocks` (amine: Uniform2754LightCapBlock).
`sumTo_add_split`, `earlyBlock`, `lateBlock`, `receipt_total_blocks` are allowance-free and come from the imported module. -/
set_option autoImplicit false
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

theorem receiptCheckAt_blocks (A : Nat) (c : Nat → Nat) :
    receiptCheckAt A c = decide (c 3 + earlyBlock c + lateBlock c ≤ A) := by
  unfold receiptCheckAt
  rw [receipt_total_blocks]

#print axioms receiptCheckAt_blocks
end Uniform2754.LightNumericBill
