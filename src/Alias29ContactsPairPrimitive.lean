import Alias29ContactsPairBare
namespace Alias29.PairLite
open FastRows
set_option exponentiation.threshold 600000

def widths (a : Fin 6) := if a.val=2 then 32 else if a.val=3 then 64 else 16
def blocks (a : Fin 6) := if a.val=0 then 0 else if a.val=4 then 2 else if a.val=5 then 9 else 1
def profile (u b : Nat) : Fin 6 := if b=0 then 0 else if b=1 then
  (if u=16 then 1 else if u=32 then 2 else 3) else if b<8 then 4 else 5
abbrev Cells := Fin 6 → Nat → Nat → Bool → Bool → Nat → Nat

def narrow (A : Cells) (u b k e l : Nat) (i o : Bool) (tag s : Nat) :=
  let r := A (profile u b) e l i o tag
  (r >>> (1120*k + 160*s)) % 2^160

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n
def choose (n k : Nat) := fall n k / fac k

def basis (u b k d e : Nat) (wide i : Bool) (a : Nat) :=
  let P := radix b ^ (k+d+1) * Bare.run (starts u b) k d e wide 1 i a
  max (P+1) (2^(20*(k+d)+130))

def blockPoly (u b k d e : Nat) (wide i : Bool) (a : Nat) :=
  let B := basis u b k d e wide i a
  radix b ^ (k+d+1) * Bare.run (starts u b) k d e wide B i a

def broad (u b k d e : Nat) (wide i : Bool) (tag s : Nat) :=
  let B := basis u b k d e wide i tag
  blockPoly u b k d e wide i tag / B^s % B

def kernel (A : Cells) (u b k d e : Nat) (wide i o : Bool) (tag s : Nat) :=
  if 7≤k+d then broad u b k d e wide i tag s
  else if wide then acc (fun j => choose d j*narrow A u b k j (d-j) i o tag s) (d+1)
  else narrow A u b k e (d-e) i o tag s
end Alias29.PairLite
