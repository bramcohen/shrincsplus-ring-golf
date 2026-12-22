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

private theorem receipt_rows (a : Nat → Rows) (c : Nat → Nat)
    (paid : ∀ q, 3 ≤ q → q ≤ 28 → cap q (a q) = c q) :
    check a = receiptCheck c := by
  have part (n : Nat) (hn : n ≤ 25) :
      sumTo (fun j => cap (3+j+1) (a (3+j+1))) n =
        sumTo (fun j => c (3+j+1)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumTo, sumTo, ih (by omega), paid (3+n+1) (by omega) (by omega)]
  unfold check receiptCheck
  exact congrArg (fun x : Nat => decide (x ≤ 117578906000))
    (by rw [paid 3 (by decide) (by decide), part 25 (by decide)])

theorem budget_of_receipts (P : Packed) (v : Nat → Payload) (c : Nat → Nat)
    (paid : ∀ q, 3 ≤ q → q ≤ 28 → receipt P q (v q) = c q) :
    budget P (fun q => fixedBill q (v q)) = receiptCheck c := by
  exact receipt_rows (fun q => rows P q (fixedBill q (v q))) c paid

#print axioms budget_of_receipts
end Uniform2754.LightNumericBill
