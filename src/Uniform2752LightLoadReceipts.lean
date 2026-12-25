import Uniform2754LightLoadReceipts
import Uniform2752LightRowPlan

/-! UNTESTED (never built; no toolchain). Allowance-parametric `receiptCheck` / `budget_of_receipts`
(amine: Uniform2754LightLoadReceipts, whose only 2,753 numeral is `117578906000` in `receiptCheck` and in `receipt_rows`),
plus `budgetAt`, the allowance-parametric `Uniform2754.LightNumericBill.budget` (which unfolds to `LightRowPlan.check`, hence
also pins the allowance). New names live in the original namespaces so `open ... (receiptCheckAt ...)` lists keep working.
`fixedBill`, `receipt`, `rows` are allowance-free and come from the imported modules. -/
set_option autoImplicit false
namespace Uniform2754.LightNumericBill
open Uniform2754.LightRootRead Uniform2754.LightRowPlan Uniform2754.LightCost
open Uniform2754.LightWidthFactors

def receiptCheckAt (A : Nat) (c : Nat → Nat) :=
  decide (c 3 + sumTo (fun j => c (3+j+1)) 25 ≤ A)

def budgetAt (A : Nat) (P : Packed) (data : Nat → Inputs) :=
  checkAt A (fun q => rows P q (data q))

private theorem receipt_rows_at (A : Nat) (a : Nat → Rows) (c : Nat → Nat)
    (paid : ∀ q, 3 ≤ q → q ≤ 28 → cap q (a q) = c q) :
    checkAt A a = receiptCheckAt A c := by
  have part (n : Nat) (hn : n ≤ 25) :
      sumTo (fun j => cap (3+j+1) (a (3+j+1))) n =
        sumTo (fun j => c (3+j+1)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sumTo, sumTo, ih (by omega), paid (3+n+1) (by omega) (by omega)]
  unfold checkAt receiptCheckAt
  exact congrArg (fun x : Nat => decide (x ≤ A))
    (by rw [paid 3 (by decide) (by decide), part 25 (by decide)])

theorem budget_of_receipts_at (A : Nat) (P : Packed) (v : Nat → Payload) (c : Nat → Nat)
    (paid : ∀ q, 3 ≤ q → q ≤ 28 → receipt P q (v q) = c q) :
    budgetAt A P (fun q => fixedBill q (v q)) = receiptCheckAt A c := by
  exact receipt_rows_at A (fun q => rows P q (fixedBill q (v q))) c paid

#print axioms budget_of_receipts_at
end Uniform2754.LightNumericBill
