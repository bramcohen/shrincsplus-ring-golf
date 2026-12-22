import Uniform2754LightCost

/-! UNTESTED. The caller supplies the live second count and fixes k and n
in the kernel reader. The common power of two is paid only once. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCost

def price (q k x n y : Nat) (p : Nat → Nat → Nat) (K : Nat → Nat → Nat → Nat)
    (a c e : Nat) :=
  sumTo (fun g =>
    sumTo (fun d =>
      let v := K e g d
      if v = 0 then 0 else p g (4+16*d+4*a+c) * v) 4 *
      (p g 2 ^ x * p g 3 ^ y)) 6 * (2^24) ^ (q-k-x-n-y)

def check (q k x n y : Nat) (p : Nat → Nat → Nat) (K W : Nat → Nat → Nat → Nat) :=
  (List.range (if x = 0 then 1 else 4)).all fun a =>
  (List.range (if y = 0 then 1 else 4)).all fun c =>
  (List.range (n+1)).all fun e => W a c e == price q k x n y p K a c e

def limited (q k x n y : Nat) (p : Nat → Nat → Nat) (K W : Nat → Nat → Nat → Nat)
    (nx ny : Nat) :=
  (List.range nx).all fun a => (List.range ny).all fun c =>
  (List.range (n+1)).all fun e => W a c e == price q k x n y p K a c e

theorem limited_full (q k x n y : Nat) (p : Nat → Nat → Nat) (K W : Nat → Nat → Nat → Nat) :
    limited q k x n y p K W (if x = 0 then 1 else 4) (if y = 0 then 1 else 4) =
      check q k x n y p K W := rfl

#print axioms limited_full
#print axioms check
end Uniform2754.LightPriceDigits
