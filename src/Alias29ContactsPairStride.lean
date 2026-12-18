import Alias29ContactsPairKernelVector
namespace Alias29.PairLite
open FastRows
def stride (k d : Nat) := 365+20*(k+d)
def fullEntry (u b k d e : Nat) (wide i : Bool) (X : Nat) :=
  let Y := X^6
  let p := fun a => Bare.run (starts u b) k d e wide Y i a
  let z := p 0 + X^2*p 1 + X^4*p 2
  radix b^(k+d+1)*(1+X)*z
def key (A : Cells) (u b k d e : Nat) (wide i : Bool) (X : Nat) :=
  if 7≤k+d then fullEntry u b k d e wide i X
  else if X=1 then acc (weights A u b k d wide i e) (nr k d)
  else acc (fun j => weights A u b k d wide i e j * X^j) (nr k d)
def slab (A : Cells) (u b k d : Nat) (wide i : Bool) :=
  let s := stride k d
  backward (s*nr k d) (fun e => key A u b k d e wide i (2^s)) (groups wide d)
def capital (A : Cells) (u b k d : Nat) (wide i : Bool) :=
  acc (fun e => key A u b k d e wide i 1) (groups wide d)
def slabCost (A : Cells) (u b k d : Nat) (wide i : Bool) (G : Gain) (e : Nat) :=
  let s := stride k d
  let L := nr k d
  if capital A u b k d wide i * acc (flat G) L < 2^s then
    ((slab A u b k d wide i * forward s (flat G) L) >>> (s*(L*e+(L-1)))) % (2^s)
  else acc (fun j => weights A u b k d wide i e j * flat G j) L
def slabPay (A : Cells) (u b k d : Nat) (wide i : Bool) (G : Gain) (e : Nat) :=
  roundUp (slabCost A u b k d wide i G e) (unit b (k+d))
end Alias29.PairLite
