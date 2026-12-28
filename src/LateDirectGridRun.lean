import LateDirectChannels

namespace Uniform2754.LateProduct.Fast.Bank.Run

structure State where
  k : Nat
  x : Nat
  y : Nat
  z : Nat
  tx : Nat
  ty : Nat
  tz : Nat
  deriving DecidableEq

structure Values where
  fine : Bool → Nat → State → Nat
  pool : Bool → Nat → Nat

def num (u b : Nat) := if b=0 then 0 else if b ≤ 2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1

def den (u b : Nat) := if b ≤ 2 then 4096*(u-1) else
  if b=3 then 8192*(u-1) else if b=4 then 131072*(u-1) else 4096

def radix (b : Nat) := if b < 2 then 255 else if b < 8 then 1445 else 2025

def boost (t : Nat) := if t=0 then 1 else if t=1 then 2 else 4

def band (D a v : Nat) (j : Bool) :=
  (if j then if a=3 then 1 else v else if a=2 ∧ v≠4 then 0 else v) * (D/2048)

def item (sym : Bool) (E T : Nat) (v : Bool → Nat) :=
  if sym then
    let x := max (v false) (v true)
    1+x*E+x*T
  else 1+v false*E+v true*T

def chunk (sym : Bool) (E T D a t : Nat) : Nat → Nat
  | 0 => 1
  | m+1 => item sym E T (band D a (boost t)) * item sym E T (band D a 1)^m

def grid (sym : Bool) (E T u b n a : Nat) (w : State) :=
  let D := den u b
  let f := item sym E T (fun _ => num u b)^(n-w.k-w.x-w.y-w.z)
  if a = 1 then
    item sym E T (band D 0 4)^(min 1 w.z) * (chunk sym E T D 3 2 (w.z-1) * f)
  else if a = 2 then
    chunk sym E T D 2 w.ty w.y * (chunk sym E T D 3 2 w.z * f)
  else
    chunk sym E T D 2 w.ty w.y * (chunk sym E T D 3 w.tz w.z * f)

def width (b n : Nat) := if b ≤ 4 then 13*n+1 else 5*n+1

def flat (u b n a : Nat) (w : State) (bits : Nat) :=
  grid false (2^(bits*(6-w.k+1))) (2^(bits*(6-w.k))) u b n a w

def diagonal (u b n a : Nat) (w : State) (bits : Nat) :=
  grid true (2^bits) 0 u b n a w

end Uniform2754.LateProduct.Fast.Bank.Run
