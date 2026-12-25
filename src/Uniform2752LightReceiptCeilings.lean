import Uniform2754LightReceiptCeilings
import Uniform2752LightLoadReceipts

/-! UNTESTED (never built; no toolchain). Allowance-parametric form of the 2,753 module `Uniform2754LightReceiptCeilings`: the allowance
`117578906000` is the argument `A`; proofs are the amine ones; allowance-free defs come from the imported `Uniform2754LightReceiptCeilings`. Original note: UNTESTED. The combined check needs only the 26 small upper bounds.
The proof of each load can remain opaque to every other load. -/
set_option autoImplicit false

namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

theorem receiptCheckAt_of_limits (A : Nat) (actual limits : Nat → Nat)
    (first : actual 3 ≤ limits 3)
    (later : ∀ j < 25, actual (3+j+1) ≤ limits (3+j+1))
    (room : receiptCheckAt (A := A) limits = true) : receiptCheckAt (A := A) actual = true := by
  have partialBound (n : Nat) (hn : n ≤ 25) :
      sumTo (fun j => actual (3+j+1)) n ≤ sumTo (fun j => limits (3+j+1)) n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [sumTo, sumTo]
      exact Nat.add_le_add (ih (by omega)) (later n (by omega))
  simp only [receiptCheckAt, decide_eq_true_eq] at room ⊢
  exact Nat.le_trans (Nat.add_le_add first (partialBound 25 (by decide))) room

#print axioms receiptCheckAt_of_limits
end Uniform2754.LightNumericBill

