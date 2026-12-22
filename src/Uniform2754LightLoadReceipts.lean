import Uniform2754LightBillPayload
import Uniform2754LightWidthFactors

/-! UNTESTED. The final comparison only reads the small receipts.
Each large numeric reduction can be checked in a separate module. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

def fixedBill (q : Nat) (v : Payload) :=
  readBill (fun i => widthPair i.val) q v

def receipt (P : Packed) (q : Nat) (v : Payload) :=
  cap q (rows P q (fixedBill q v))

def receiptCheck (c : Nat → Nat) :=
  decide (c 3 + sumTo (fun j => c (3+j+1)) 25 ≤ 117578906000)

theorem budget_of_receipts (P : Packed) (v : Nat → Payload) (c : Nat → Nat)
    (paid : ∀ q, 3 ≤ q → q ≤ 28 → receipt P q (v q) = c q) :
    budget P (fun q => fixedBill q (v q)) = receiptCheck c := by
  have part (n : Nat) (hn : n ≤ 25) :
      sumTo (fun j => receipt P (3+j+1) (v (3+j+1))) n =
        sumTo (fun j => c (3+j+1)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumTo, sumTo, ih (by omega), paid (3+n+1) (by omega) (by omega)]
  change decide (receipt P 3 (v 3) +
    sumTo (fun j => receipt P (3+j+1) (v (3+j+1))) 25 ≤ 117578906000) = _
  rw [paid 3 (by decide) (by decide), part 25 (by decide)] <;> rfl

#print axioms budget_of_receipts
end Uniform2754.LightNumericBill
