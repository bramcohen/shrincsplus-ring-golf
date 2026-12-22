import Uniform2754LightBroad

/-! UNTESTED. Pack the broad coefficients by shifting the suffix one field
at a time. The identity also covers overlapping fields and zero shift. -/
namespace Uniform2754.LightMode

def shiftSumN (f : Nat → Nat) (bits : Nat) : Nat → Nat
  | 0 => f 0
  | k+1 => f 0 + (shiftSumN (fun j => f (j+1)) bits k <<< bits)

private theorem base_tail (f : Nat → Nat) (T k : Nat) :
    baseSumN f T (k+1) = f 0 + baseSumN (fun j => f (j+1)) T k * T := by
  induction k with
  | zero => simp [baseSumN]
  | succ k ih =>
    rw [baseSumN, ih, baseSumN,
      Nat.add_mul, Nat.add_assoc, Nat.pow_succ T (k+1), Nat.mul_assoc]

theorem shiftSumN_eq (f : Nat → Nat) (bits k : Nat) :
    shiftSumN f bits k = baseSumN f (2^bits) k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [shiftSumN, ih, Nat.shiftLeft_eq, base_tail]

#print axioms shiftSumN_eq
end Uniform2754.LightMode
