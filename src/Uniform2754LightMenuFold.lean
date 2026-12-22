import Uniform2754LightCost

/-! UNTESTED. Evaluate a homogeneous sum in one forward pass. Retain
the next power of the first menu entry alongside the partial value.
Neither entry needs to be nonzero. -/
namespace Uniform2754.LightCost

def menuFold (x y : Nat) (f : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1, f 0)
  | j+1 =>
    let prev := menuFold x y f j
    let power := prev.1*x
    (power, prev.2*y + f (j+1)*power)

private theorem menuStep (f : Nat → Nat) (j : Nat) :
    sumTo f (j+1) = sumTo f j + f j := rfl

private theorem raiseDegree (x y : Nat) (f : Nat → Nat) (j m : Nat) (le : m ≤ j+1) :
    sumTo (fun s => f s * (x^s * y^(j-s))) m * y =
      sumTo (fun s => f s * (x^s * y^(j+1-s))) m := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [menuStep, menuStep, Nat.add_mul, ih (by omega),
      show j+1-m = j-m+1 by omega, Nat.pow_succ y (j-m)]
    simp only [Nat.mul_assoc]

theorem menuFold_eq (x y : Nat) (f : Nat → Nat) (j : Nat) :
    menuFold x y f j =
      (x^j, sumTo (fun s => f s * (x^s * y^(j-s))) (j+1)) := by
  induction j with
  | zero => simp [menuFold, sumTo]
  | succ j ih =>
    rw [menuFold, ih, menuStep _ (j+1)]
    simp only [raiseDegree x y f j (j+1) (Nat.le_refl _), Nat.pow_succ x j,
      Nat.sub_self, Nat.pow_zero, Nat.mul_one]

#print axioms menuFold_eq
end Uniform2754.LightCost
