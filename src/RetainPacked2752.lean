import Alias29ContactsPairGather

/-! Natural arithmetic for the packed walk. The two matrix cases specialize
the projection and unrestricted formulas with the digit widths from
`billVector`. Keeping this module independent of the price hierarchy lets
the kernel check a numeric block without loading the full proof. -/
namespace RetainPacked2752
open Alias29
set_option autoImplicit false
set_option exponentiation.threshold 65536
set_option maxRecDepth 32000

def add (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => add f n + f n

def pay (a b : Nat) := if a = 0 then 0 else a*b
def read (bits r P : Nat) := (P >>> (bits*r)) % (2^bits)

def widen (value : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => widen value n + (read 512 n value <<< (1363*n))

def kind (u b : Nat) : Fin 6 := if b=0 then 0 else if b=1 then
  (if u=16 then 1 else if u=32 then 2 else 3) else if b<8 then 4 else 5

def width (a : Fin 6) := if a.val=2 then 32 else if a.val=3 then 64 else 16
def block (a : Fin 6) := if a.val=0 then 0 else if a.val=4 then 2 else if a.val=5 then 9 else 1

def component (broad : Bool) (u b e l : Nat) (i seen a c r out : Bool) (tag : Nat) :=
  let n := fun z : Bool => if z then l else e
  let m : PairLite.Mask := fun j =>
    if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : PairLite.Mask := fun j =>
    if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => if broad then PairLite.freeAt u b 0 n v (2^1363) m
    else PairLite.gathered u b n v (2^512) (2^14848) (28-e-l) m d
  if seen || a || c || r || out then
    if i || a || c || r then
      2*g true*(if 3=tag then 1 else 0) + (g false-g true)*(if 2=tag then 1 else 0)
    else 8*g true*(if 0=tag then 1 else 0) + 4*(g false-g true)*(if 1=tag then 1 else 0)
  else 0

def matrix (broad : Bool) (u b e l : Nat) (i seen out : Bool) (tag : Nat) :=
  let f := fun a c r => component broad u b e l i seen a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

def narrow (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  let a := kind u b
  let source := matrix false (width a) (block a) e l i j h t.val
  widen (read 14848 k source) (k+e+l+1)

def stretch (b k : Nat) :=
  let t := FastRows.cap b+1
  PairLite.center b (2^1363) t t t t ^ k

def bill (C u b q k : Nat) (i j : Bool) (M : Nat → Nat) (n : Nat) (h : Bool) (t : Fin 4) :=
  if n ≤ C then
    add (fun e => pay (M (e+(q+1)*(n-e))) (narrow u b k e (n-e) i j h t)) (n+1)
  else
    add (fun e => pay (M (e+(q+1)*(n-e))) (matrix true u b e (n-e) i j h t.val)) (n+1) *
      stretch b k

end RetainPacked2752
