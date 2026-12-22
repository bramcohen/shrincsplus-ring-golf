import Uniform2754LightCountBill

/-! UNTESTED. The first source uses its given fee. Every other ticket
uses the projected Horner pass, skipped when the total count is zero. -/
namespace Uniform2754.LightCountBill
open Uniform2754.LightCost

abbrev Labels := Nat → Nat → Nat → Nat → Nat → Nat

def prefixSum (q k x : Nat) (ordinary : Labels) (wild : Nat) (fee : Labels) :=
  sumTo (fun y => sumTo (fun z =>
    sumTo (fun a => sumTo (fun c => sumTo (fun d =>
      let v := ordinary y z a c d + wild
      if v == 0 then 0 else v * fee y z a c d)
      (if z == 0 then 1 else 2)) (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2))
    (q+1-k-x-y)) (q+1-k-x)

def ticketSum (D R q k x : Nat) (ordinary : Labels) (wild : Nat)
    (T : Counts) (W : Prices) :=
  prefixSum q k x ordinary wild fun y z a c d =>
    pass D R q k x y a c (T y z c d) W

#print axioms prefixSum
#print axioms ticketSum
end Uniform2754.LightCountBill
