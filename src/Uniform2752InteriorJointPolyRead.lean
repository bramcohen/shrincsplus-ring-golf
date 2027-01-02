import Uniform2752InteriorJointTailValue
import Uniform2752InteriorJointFieldWords
import Uniform2752InteriorJointAtomProduct

/-! JointPolyRead2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
set_option exponentiation.threshold 512
private theorem shifted (s : Nat) (v : List Nat) (k : Nat) :
    encode s (digitsOf (v.zipIdx k)) = (2^s)^k * poly (2^s) v := by
  induction v generalizing k with
  | nil => simp [poly,encode,digitsOf,mass,emit]
  | cons a v ih =>
    have e := ih (k+1)
    simp only [encode,digitsOf,mass,emit,List.zipIdx_cons,List.map_cons,List.sum_cons] at e ⊢
    rw [e]
    have hz : hit (0 : Fin 16).val 0 0 = 1 := by decide
    rw [hz,Nat.one_mul,poly,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm a]

theorem polyRead (xs : List Atom) (v : List Nat) (a h : Nat)
    (e : ∀ B : Nat, evalAt B 0 xs = a * poly B v) :
    mass (counts h xs) 0 0 = a * v.getD h 0 := by
  let ys := times a (lanes v)
  let s := weight xs + weight ys
  have big : s < 2^s := Nat.lt_two_pow_self
  have bx : weight xs < 2^s := by unfold s at *; omega
  have bys : weight ys < 2^s := by unfold s at *; omega
  have eq : encode s xs = encode s ys := by
    unfold ys
    rw [encodeTimes,lanes,shifted,Nat.pow_zero,Nat.one_mul]
    exact e _
  have xread : (encode s xs >>> (s*h)) % 2^s = mass (counts h xs) 0 0 :=
    readMass xs s 0 0 h bx
  have yread : (encode s ys >>> (s*h)) % 2^s = coeffAt ys h :=
    readMass ys s 0 0 h bys
  rw [← xread,eq,yread]
  exact (coeffTimes a (lanes v) h).trans (congrArg (a*·) (laneAt v h))
#print axioms polyRead
end Uniform2752InteriorBandCore.Exact
