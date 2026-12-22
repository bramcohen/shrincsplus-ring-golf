import Uniform2754LightLoadReceipts

/-! UNTESTED. The combined check needs only the 26 small upper bounds.
The proof of each load can remain opaque to every other load. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

theorem receiptCheck_of_limits (actual limits : Nat → Nat)
    (first : actual 3 ≤ limits 3)
    (later : ∀ j < 25, actual (3+j+1) ≤ limits (3+j+1))
    (room : receiptCheck limits = true) : receiptCheck actual = true := by
  have partialBound (n : Nat) (hn : n ≤ 25) :
      sumTo (fun j => actual (3+j+1)) n ≤ sumTo (fun j => limits (3+j+1)) n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [sumTo, sumTo]
      exact Nat.add_le_add (ih (by omega)) (later n (by omega))
  simp only [receiptCheck, decide_eq_true_eq] at room ⊢
  exact Nat.le_trans (Nat.add_le_add first (partialBound 25 (by decide))) room

#print axioms receiptCheck_of_limits
end Uniform2754.LightNumericBill
