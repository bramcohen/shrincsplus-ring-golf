import Alias29ContactsPairStride
namespace Alias29.PairLite.Tape
open FastRows

def size (j : Nat) :=
  if j = 0 then 0 else if j ≤ 3 then 1 else if j ≤ 5 then 2 else if j ≤ 7 then 3 else 4
def tag (j : Nat) :=
  if j ≤ 3 then j-1 else if j ≤ 5 then j-3 else if j ≤ 7 then j-5 else 2
def lift (n t : Nat) :=
  if 4 ≤ n then 2 else if 2 ≤ n then max 1 t else t
def code (a t : Nat) :=
  if a = 0 then 0 else if a = 1 then t+1 else if a = 2 then t+3 else if a = 3 then t+5 else 8
def num (u b : Nat) := if b=0 then 0 else if b ≤ 2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1
def den (u b : Nat) := if b ≤ 2 then 4096*(u-1) else
  if b=3 then 8192*(u-1) else if b=4 then 131072*(u-1) else 4096
def enter (a s t : Nat) :=
  if a ≤ 1 then 0
  else if a = 2 then (if s < 2 ∧ t ≠ 4 then 0 else 2*t)
  else if a = 3 then (if s < 2 then 2*t else 2)
  else 1
def palette (t n : Nat) (F : Nat → Nat) :=
  let u := min t n
  let o := if t=2 then 1 else 0
  F 1 ^ (n-u) * (F 2 ^ (u-o) * F 4 ^ o)
def localMass (u b n y z E L : Nat) :=
  let D := den u b
  let part := fun a t => 1 + enter a 0 t * (D/4096) * E + enter a 2 t * (D/4096) * L
  let spare := fun d : Bool => if size z=4 ∨ (size y=4 ∧ d=true) then D/2048 else num u b
  let extra := 1 + spare false * E + spare true * L
  palette (tag y) (size y) (part 2) * palette (tag z) (size z) (part 3) * extra^(n-size y-size z)
def broadMass (n E L : Nat) :=
  let f := fun t => 1 + t*E + t*L
  f 1 ^ (n-min 4 n) * (f 2 ^ (min 4 n-min 2 n) * f 4 ^ min 2 n)

abbrev Rates := Bool → Nat → Nat → Nat → Nat → Nat → Nat
def flag (i j : Bool) := if i then 2 else if j then 1 else 0
def guarded (B : Rates) (w : Bool) (f k x y z : Nat) :=
  let a := fun g => if w then B true g k 0 0 0 else B false g k x y z
  if f=1 then max (a 0) (a 1) else a f
def gain (B : Rates) (w : Bool) (f a x y : Nat) : Gain :=
  fun o t s =>
    let r := min 4 (a-s)
    let g := if o then 2 else if f≠0 ∨ t=2 then 1 else 0
    guarded B (w || decide (6≤s)) g s (code r (lift r t)) x y
def charge (A : Cells) (u b : Nat) (B : Rates) (broad next : Bool) (f k x y d e : Nat) :=
  slabPay A u b k d broad (decide (f=2)) (gain B next f (k+d) x y) e
def bottom (R : Nat) (P : Nat → Nat) (n : Nat) :=
  roundUp (acc (fun d => P d * R^(n-d)) (n+1)) (R^n)
def broad (A : Cells) (u b q : Nat) (B : Rates) (f k : Nat) :=
  let n := q-k
  let R := 1+broadMass n 1 1
  bottom 2048 (fun d => (broadMass n R 0 / R^d % R) * charge A u b B true true f k 0 0 d 0) n
def peak (x : Nat → Nat) : Nat → Nat
  | 0 => x 0
  | n+1 => max (x (n+1)) (peak x n)
def tailCost (A : Cells) (u b : Nat) (B : Rates) (f k d : Nat) :=
  peak (charge A u b B false true f k 0 0 d) d
def clipped (n d y : Nat) :=
  let z := min (size y) (n-d)
  code z (lift z (if z=0 then 0 else tag y))
def price (A : Cells) (u b q D : Nat) (B : Rates) (f k x y z : Nat) :=
  let n := q-k-size x
  let M := localMass u b n y z
  let R := 1+M 1 1
  let L := M (R^(D+1)) (R^D)
  let H := M R R
  bottom (den u b) (fun d => if d<D then
      acc (fun e => (L / R^(D*d+e) % R) *
        charge A u b B false false f k x (clipped n d y) d e) (d+1)
    else (H / R^d % R) * tailCost A u b B f k d) n
end Alias29.PairLite.Tape
