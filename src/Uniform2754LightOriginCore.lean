import Uniform2754LightOriginFold

/-! UNTESTED. All origins use the same 24 menu entries. The multiplier
combines the binomial base, the transition radix and the unused-slot scale. -/
namespace Uniform2754.LightOriginFold
open Uniform2754.LightCost

abbrev Matrix := Nat → Nat → Nat

def dot (hits M : Matrix) :=
  sumTo (fun g => sumTo (fun d =>
    let v := M g d
    if v = 0 then 0 else hits g d * v) 4) 6

def core (q u R : Nat) (hits : Matrix) (K : Nat → Matrix) :=
  total q ((u-1)*R*(2^24)+1) (fun k => dot hits (K k))

theorem dot_price (q k : Nat) (p : Nat → Nat → Nat) (K : Nat → Matrix) :
    LightPriceDigits.price q k 0 0 0 p K 0 0 0 =
      dot (fun g d => p g (4+16*d)) (K 0) * (2^24)^(q-k) := by
  simp [LightPriceDigits.price, dot]

#print axioms dot_price
end Uniform2754.LightOriginFold
