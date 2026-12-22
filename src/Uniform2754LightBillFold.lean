import Uniform2754LightCost

/-! UNTESTED. The coefficient for n loses one factor of D and one of R
on the next step. The recurrence uses no division, even for zero bases. -/
namespace Uniform2754.LightBillFold
open Uniform2754.LightCost

def accumulate (scale : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | j+1 => accumulate scale f j * scale + f (j+1)

theorem accumulate_eq (D R q k : Nat) (f : Nat → Nat) (m : Nat) (hm : k+m ≤ q) :
    D^(q-m) * R^(q-(k+m)) * accumulate (D*R) f m =
      sumTo (fun n => D^(q-n) * R^(q-(k+n)) * f n) (m+1) := by
  induction m with
  | zero => simp [accumulate, sumTo]
  | succ m ih =>
    rw [sumTo, ← ih (by omega), accumulate, Nat.mul_add]
    have step : D^(q-m) * R^(q-(k+m)) =
        D^(q-(m+1)) * R^(q-(k+(m+1))) * (D*R) := by
      rw [show q-m = q-(m+1)+1 by omega,
        show q-(k+m) = q-(k+(m+1))+1 by omega, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    rw [step]
    exact congrArg (fun z => z + D^(q-(m+1)) * R^(q-(k+(m+1))) * f (m+1)) (by ac_rfl)

def bill (D R q k x : Nat) (f : Nat → Nat) :=
  D^(k+x) * R^x * accumulate (D*R) f (q-k-x)

theorem bill_eq (D R q k x : Nat) (f : Nat → Nat) (size : k+x ≤ q) :
    bill D R q k x f =
      sumTo (fun n => D^(q-n) * R^(q-(k+n)) * f n) (q-k-x+1) := by
  rw [← accumulate_eq D R q k f (q-k-x) (by omega), bill,
    show q-(q-k-x) = k+x by omega, show q-(k+(q-k-x)) = x by omega]

#print axioms bill_eq
end Uniform2754.LightBillFold
