import Uniform2754LateProductArray
import Uniform2754LateProductPeakRaw

namespace Uniform2754.LateProduct
open Digits
set_option exponentiation.threshold 1024

structure Rates where
  plain : Digits.Options
  y : Linear
  z : Linear

def readCell (m x e l : Nat) := Digits.get base x (e + m*l)

def iter (p : Digits.Options) (m x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => Digits.next p m (iter p m x t)

def checkFields (p : Digits.Options) (d x : Nat) :=
  let m := d+1
  (List.range d).all fun t =>
    let w := iter p m x t
    fields (m*m) w == w

abbrev NatTable := Nat → Nat → Nat

def single (p : Linear) (f : NatTable) : NatTable :=
  fun e l => ceilRatio (p.apply (f e l) (f (e+1) l) (f e (l+1))) Digits.unit

def maxPrice (p : Rates) (d x : Nat) :=
  let f := fun t => readCell (d+1) (iter p.plain (d+1) x t)
  let last := f d 0 0
  let one := if 1 ≤ d then max (single p.y (f (d-1)) 0 0) (single p.z (f (d-1)) 0 0) else 0
  let two := if 2 ≤ d then single p.y (single p.z (f (d-2))) 0 0 else 0
  max last (max one two)

def withSlots (p : Rates) (d x : Nat) : Option Nat :=
  if checkFields p.plain d x then some (maxPrice p d x) else none

end Uniform2754.LateProduct
