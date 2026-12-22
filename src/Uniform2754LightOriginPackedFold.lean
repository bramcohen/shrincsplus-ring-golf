import Uniform2754LightOriginSideFold
import Uniform2754LightRootPacked

/-! UNTESTED. Evaluate a complete root numerator using both side
recurrences followed by the binomial recurrence. -/
namespace Uniform2754.LightOriginFold
open Uniform2754.LightCost Uniform2754.LightRootRead

def packedFold (P : Packed) (q u R : Nat) (p : Nat → Nat → Nat) (hits : Nat → Nat) :=
  total q ((u-1)*R*(2^24)+1) (fun k =>
    sideFold p hits P.read k false + sideFold p hits P.read k true)

private theorem addSides (f g : Nat → Nat) (n : Nat) :
    sumTo f n + sumTo g n = sumTo (fun j => f j + g j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [← ih]
    omega

theorem packedFold_eq (P : Packed) (q u R : Nat) (p : Nat → Nat → Nat) (hits : Nat → Nat) :
    packedFold P q u R p hits = sixCore q u R p hits P.read := by
  unfold packedFold sixCore
  apply congrArg (total q ((u-1)*R*(2^24)+1))
  funext k
  rw [sideFold_eq, sideFold_eq, addSides, sixRow]

#print axioms packedFold_eq
end Uniform2754.LightOriginFold
