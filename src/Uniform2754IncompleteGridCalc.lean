import Std

namespace Uniform2754.GridCalc
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 250000
set_option Elab.async false

abbrev Price := Nat × Nat

def size (n a b : Nat) :=
  if n = 8 then if a ≤ b then 2^128-59 else 2^64 else (2:Nat)^192

def search (n b target : Nat) : Nat → Nat → Nat
  | 0, x => x+1
  | k+1, x =>
    let y := x + 2^k
    search n b target k (if y^n*b < target then y else x)

def root (n a b : Nat) : Price :=
  let s := size n a b
  (search n b (a*s^n) 201 0,s)

def valid (n a b : Nat) : Bool :=
  let p := root n a b
  decide ((p.1-1)^n*b < a*p.2^n ∧ a*p.2^n ≤ p.1^n*b)

def power (p : Price) (n : Nat) : Price := (p.1^n,p.2^n)
def mul (p q : Price) : Price := (p.1*q.1,p.2*q.2)
def le (p q : Price) := decide (p.1*q.2 ≤ q.1*p.2)

def low (r : Nat) := if r < 4 then 4 else if r < 8 then 6 else 7
def high (r : Nat) := if r < 4 then 6 else if r < 8 then 7 else 8
def chord (r : Nat) (p x y : Price) :=
  let m := r*(high r-low r)
  let w := 8*(r-1)-r*low r
  le (power p m) (mul (power x (m-w)) (power y w))

def wave (r d j : Nat) :=
  let x := 2^(d*(r-1))
  let a := 2^(d*j*low r)
  let b := 2^(d*j*high r)
  valid r 1 x && valid 8 1 a && valid 8 1 b &&
    chord r (power (root r 1 x) j) (root 8 1 a) (root 8 1 b)

def denom (r a i : Nat) := 2^(min 2 (a-i)+(i-a)*(r-1))
def nodeBase (a i : Nat) := (2^(a-i))^8
def nodeDiv (a e i : Nat) := 2^(e*(i-a)+(8-e)*min 2 (a-i))
def mark (r a i : Nat) := mul (2^(a-i),1) (root r 1 (denom r a i))
def node (a e i : Nat) := root 8 (nodeBase a i) (nodeDiv a e i)

def terminal (r a i : Nat) :=
  valid r 1 (denom r a i) &&
  valid 8 (nodeBase a i) (nodeDiv a (low r) i) &&
  valid 8 (nodeBase a i) (nodeDiv a (high r) i) &&
  chord r (mark r a i) (node a (low r) i) (node a (high r) i) &&
  (if i < 9 then valid r 1 (denom r a (i+1)) && le (mark r a (i+1)) (mark r a i) else true)

end Uniform2754.GridCalc
