import Alias29ContactsPairGatherCell
namespace Alias29.PairLite.Bare
def slot (v : Bool) (X j : Nat) :=
  (if v then 0 else 32) +
    (if j=0 then 30+2*X else if j=1 then 28+4*X else if j=2 then 24+8*X else 16+16*X)
def active (start : Nat) (v : Bool) (X j : Nat) :=
  if j<start then 0 else slot v X j

def ask (start : Nat) (v : Bool) (X : Nat) (s : Bool) (j : Nat) :=
  if s then (if j<start then 0 else 128*(16+slot v X j)) else 2
def charge (start d e : Nat) (wide v : Bool) (X : Nat) (i a c r : Bool) :=
  let h := (if i then 2 else 0) + (if a then 2 else 0)
  let l := (if c then 2 else 0) + (if r then 2 else 0)
  let U := active start v X 0 + active start v X 1
  let V := active start v X 2 + active start v X 3
  let fee := if wide then fall d (l+h) else fall (d-e) l * fall e h
  if fee=0 then 0 else
    let seats := ask start v X i 0 * (ask start v X a 1 *
      (ask start v X c 2 * ask start v X r 3))
    if seats=0 then 0 else
      let free := if wide then (U+V)^(d-(l+h)) else V^(d-e-l) * U^(e-h)
      fee * free * seats

def claim (start d e : Nat) (wide : Bool) (X : Nat) (i : Bool) (tag : Nat) :=
  let f := fun a c r =>
    let z := fun v => charge start d e wide v X i a c r
    if i || a || c || r then (if tag=2 then z false+z true else 0)
    else if tag=0 then 8*z true else if tag=1 then 4*(z false-z true) else 0
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))
def run (start k d e : Nat) (wide : Bool) (X : Nat) (i : Bool) (tag : Nat) :=
  (15+X)^k * claim start d e wide X i tag
end Alias29.PairLite.Bare
