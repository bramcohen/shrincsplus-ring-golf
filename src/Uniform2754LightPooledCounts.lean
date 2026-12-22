import Uniform2754LightCountPrefix

/-! UNTESTED. At fixed y,tx,ty all last counts and last tags use the
same projected prices. Pool their weighted arrival digits first. -/
namespace Uniform2754.LightCountBill
open Uniform2754.LightCost

def pooledDigit (q k x : Nat) (ordinary : Labels) (wild : Nat) (T : Counts)
    (y a c n e : Nat) :=
  sumTo (fun z => sumTo (fun d =>
    let v := ordinary y z a c d + wild
    if v == 0 then 0 else v * T y z c d n e)
    (if z == 0 then 1 else 2)) (q+1-k-x-y)

def pooledSum (D R q k x : Nat) (ordinary : Labels) (wild : Nat)
    (T : Counts) (W : Prices) :=
  sumTo (fun y => sumTo (fun a => sumTo (fun c =>
    pass D R q k x y a c (pooledDigit q k x ordinary wild T y a c) W)
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)) (q+1-k-x)

#print axioms pooledSum
end Uniform2754.LightCountBill
