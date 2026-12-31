import Alias29ContactsPairRankLite
namespace Alias29.PairLite
open FastRows

def series (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1+x*series x n

def summed (u b : Nat) (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
  totalCost b fun x y z w =>
    let a := calcOrient b d x y z w
    if a=0 then 0 else
      a * (calcTerm u b 0 n v R m x y z w * series (T*center b R x y z w) L:Nat)

def freeAt (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m : Mask) :=
  let t := cap b+1
  radix b * calcTerm u b k n v R m t t t t

def gathered (u b : Nat) (n : Bool → Nat) (v : Bool) (R T L : Nat) (m d : Mask) :=
  if freeAt u b 0 n v R m=0 then 0 else (summed u b n v R T L m d).toNat

def quoted (u b : Nat) (n : Bool → Nat) (R T L : Nat) (i a c r out : Bool) (tag : Nat) :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else out
  let g := fun v => gathered u b n v R T L m d
  if i || a || c || r then (if tag=2 then g false + g true else 0)
  else if tag=0 then 8*g true else if tag=1 then 4*(g false-g true) else 0

def matrix (u b e l : Nat) (R T L : Nat) (i out : Bool) (tag : Nat) :=
  let n := fun a => if a then l else e
  let f := fun a c r => quoted u b n R T L i a c r out tag
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))
end Alias29.PairLite
-- probe orig032 1231
