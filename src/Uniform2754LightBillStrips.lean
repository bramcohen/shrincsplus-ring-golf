import Uniform2754LightBillPayload

/-! UNTESTED. A strip fixes the first count k and sums the second count.
Its subtotal is the only entry retained for that stage, width and k. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost

abbrev Strips := Nat → Fin 3 → Nat → Nat

def fromStrips (q : Nat) (root : Payload) (s : Strips) : Payload :=
  fun i n => if n < 36 then root i n else sumTo (s (n-35) i) (q+1)

theorem fromStrips_eq (q : Nat) (root : Payload) (s : Strips) (A : Inputs)
    (front : ∀ i, ∀ n < 36, root i n = packBill A i n)
    (back : ∀ b, 1 ≤ b → b ≤ 7 → ∀ i, sumTo (s b i) (q+1) = A.amount b i)
    (i : Fin 3) (n : Nat) (hn : n < 43) :
    fromStrips q root s i n = packBill A i n := by
  unfold fromStrips
  split
  · exact front i n (by omega)
  · rw [packBill, if_neg (show ¬n < 12 by omega), if_neg (show ¬n < 36 by omega)]
    exact back (n-35) (by omega) (by omega) i

#print axioms fromStrips_eq
end Uniform2754.LightNumericBill
