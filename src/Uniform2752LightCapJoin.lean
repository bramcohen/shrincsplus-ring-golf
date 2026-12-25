import Uniform2754LightCapJoin
import Uniform2752LightCapBlock
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightCapJoin`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightCapJoin`. Original note: UNTESTED. The `receiptCheck` premise from three independent block ceilings and their total: the initial cap, the early block of loads four through
nineteen and the late block of loads twenty through twenty eight, each bounded by its own ceiling, with the ceiling total at most the budget. No
per load evidence is re-evaluated. -/
set_option autoImplicit false

namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. `receiptCheckAt (A := A) c = true` from the three block ceilings. -/
theorem receiptCheckAt_of_blocks (A : Nat) (c : Nat → Nat) (c0 E L : Nat) (h0 : c 3 ≤ c0) (hE : earlyBlock c ≤ E) (hL : lateBlock c ≤ L)
    (htotal : c0 + E + L ≤ A) : receiptCheckAt (A := A) c = true := by
  rw [receiptCheckAt_blocks]
  apply decide_eq_true
  omega

#print axioms receiptCheckAt_of_blocks
end Uniform2754.LightNumericBill

