import Uniform2752InteriorJointTailStep

/-! JointTailValue2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
def poly (B : Nat) : List Nat → Nat
  | [] => 0
  | a::v => a+B*poly B v

private theorem zipValue (v : List Nat) (x y B : Nat) :
    poly B ((v.zip (v.tail ++ [0])).map (fun p => p.2*x + p.1*y)) =
      poly B v.tail * x + poly B v * y := by
  induction v with
  | nil => simp [poly]
  | cons a t ih =>
    cases t with
    | nil => simp [poly]
    | cons b t =>
      change b*x + a*y + B*poly B (((b::t).zip ((b::t).tail ++ [0])).map
        (fun p => p.2*x + p.1*y)) = poly B (b::t)*x + (a+B*poly B (b::t))*y
      rw [ih]
      simp only [poly,List.tail_cons,Nat.mul_add,Nat.add_mul]
      ac_rfl

theorem stepValue (v : List Nat) (x y B : Nat) :
    poly B (step v x y) = poly B v * (x+y*B) := by
  cases v with
  | nil => simp [step,poly]
  | cons a t =>
    rw [step,poly,zipValue]
    simp only [poly,List.tail_cons,Nat.mul_add,Nat.add_mul]
    ac_rfl

theorem repeatedValue (v : List Nat) (x y B n : Nat) :
    poly B (repeated x y n v) = poly B v * (x+y*B)^n := by
  induction n with
  | zero => simp [repeated]
  | succ n ih => rw [repeated,stepValue,ih,Nat.pow_succ,Nat.mul_assoc]
#print axioms stepValue
#print axioms repeatedValue
end Uniform2752InteriorBandCore.Exact
