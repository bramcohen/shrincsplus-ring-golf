import Uniform2754LightBillStrips

/-! UNTESTED. Store the twelve raw base values per shared menu once.
Hit counts and positive stages can vary independently between loads. -/
namespace Uniform2754.LightNumericBill

def rootFields (raw hits : Payload) : Payload :=
  fun i n => if n < 12 then max 1 (raw i n) else hits i (n-12)

def threeFields (raw hits : Payload) (amount : Nat → Fin 3 → Nat) : Payload :=
  fun i n => if n < 36 then rootFields raw hits i n else amount (n-35) i

theorem rootFields_eq (raw hits : Payload) (base : Fin 3 → Nat → Nat → Nat)
    (matchBase : ∀ i, ∀ g < 6, ∀ j < 2, raw i (2*g+j) = base i g j)
    (i : Fin 3) (n : Nat) :
    rootFields raw hits i n =
      if n < 12 then max 1 (base i (n/2) (n%2)) else hits i (n-12) := by
  unfold rootFields
  by_cases h : n < 12
  · have e := matchBase i (n/2) (by omega) (n%2) (by omega)
    rw [show 2*(n/2)+n%2 = n by omega] at e
    rw [e]
  · simp only [if_neg h]

theorem threeFields_eq (raw hits : Payload) (amount : Nat → Fin 3 → Nat) (A : Inputs)
    (front : ∀ i, ∀ n < 36, rootFields raw hits i n = packBill A i n)
    (back : ∀ b, 1 ≤ b → b ≤ 6 → ∀ i, amount b i = A.amount b i)
    (i : Fin 3) (n : Nat) (hn : n < 42) :
    threeFields raw hits amount i n = packBill A i n := by
  unfold threeFields
  split
  · exact front i n (by omega)
  · rw [packBill, if_neg (show ¬n < 12 by omega), if_neg (show ¬n < 36 by omega)]
    exact back (n-35) (by omega) (by omega) i

#print axioms rootFields_eq
#print axioms threeFields_eq
end Uniform2754.LightNumericBill
