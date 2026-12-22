import Uniform2754LightCapSupport

/-! UNTESTED. `receiptCheck` decomposed into the initial cap at load three, the loads four through nineteen and the loads twenty through twenty eight,
with no overlap and no omitted endpoint. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

/-- UNTESTED. A bounded sum splits at any point. -/
theorem sumTo_add_split (f : Nat → Nat) (m n : Nat) : sumTo f (m+n) = sumTo f m + sumTo (fun j => f (m+j)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [← Nat.add_assoc, sumTo_succ, sumTo_succ, ih, Nat.add_assoc]

/-- UNTESTED. The three blocks of the receipt total. -/
def earlyBlock (c : Nat → Nat) := sumTo (fun j => c (4+j)) 16

def lateBlock (c : Nat → Nat) := sumTo (fun j => c (20+j)) 9

/-- UNTESTED. The receipt total is the initial cap plus the early block plus the late block. -/
theorem receipt_total_blocks (c : Nat → Nat) :
    c 3 + sumTo (fun j => c (3+j+1)) 25 = c 3 + earlyBlock c + lateBlock c := by
  have h : sumTo (fun j => c (3+j+1)) 25 = sumTo (fun j => c (3+j+1)) 16 + sumTo (fun j => c (3+(16+j)+1)) 9 :=
    sumTo_add_split (fun j => c (3+j+1)) 16 9
  rw [h, Nat.add_assoc]
  unfold earlyBlock lateBlock
  have e1 : sumTo (fun j => c (3+j+1)) 16 = sumTo (fun j => c (4+j)) 16 := by
    congr 1
    funext j
    congr 1
    omega
  have e2 : sumTo (fun j => c (3+(16+j)+1)) 9 = sumTo (fun j => c (20+j)) 9 := by
    congr 1
    funext j
    congr 1
    omega
  rw [e1, e2]

/-- UNTESTED. `receiptCheck` in terms of the three blocks. -/
theorem receiptCheck_blocks (c : Nat → Nat) :
    receiptCheck c = decide (c 3 + earlyBlock c + lateBlock c ≤ 117578906000) := by
  unfold receiptCheck
  rw [receipt_total_blocks]

#print axioms receipt_total_blocks
#print axioms receiptCheck_blocks
end Uniform2754.LightNumericBill
