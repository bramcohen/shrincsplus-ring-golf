import Alias29ContactsPairKernelDot
namespace Alias29.PairLite
open FastRows
abbrev Gain := Bool → Nat → Nat → Nat
def groups (wide : Bool) (d : Nat) := if wide then 1 else d+1
def nr (k d : Nat) := (k+d+1)*6
def flat (G : Gain) (j : Nat) := G (decide (j%2=1)) ((j%6)/2) (j/6)
def weights (A : Cells) (u b k d : Nat) (wide i : Bool) (e : Nat) :=
  flat (kernel A u b k d e wide i)
def unit (b n : Nat) := 8*(16*radix b)^(n+1)
def roundUp (x d : Nat) := (x+d-1)/d
def contracted (A : Cells) (u b k d : Nat) (wide i : Bool) (G : Gain) (e : Nat) :=
  dot (365+20*(k+d)) (groups wide d) (nr k d) (weights A u b k d wide i) (flat G) e
def paid (A : Cells) (u b k d : Nat) (wide i : Bool) (G : Gain) (e : Nat) :=
  roundUp (contracted A u b k d wide i G e) (unit b (k+d))
end Alias29.PairLite
