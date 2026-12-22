import Uniform2754LateProductSetup
import Uniform2754LateProductCache
import Uniform2754LateProductDotRaw

namespace Uniform2754.LateProduct.Axis
open Digits
set_option exponentiation.threshold 1024

/-- The terminal rows have support only on the early axis. -/
def advance (p : Options) (m v : Nat) :=
  let e := v >>> 768
  let a := selectMax m (p.fresh.apply v e 0) (p.x.apply v e 0)
  let b := selectMax m (p.y.apply v e 0) (p.z.apply v e 0)
  rounded m (selectMax m a b)

def walk (p : Options) (m x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => advance p m (walk p m x t)

def fieldsOK (p : Options) (d x : Nat) :=
  (List.range d).all fun t =>
    let w := walk p (d+1) x t
    fields (d+1) w == w

def line (x e l : Nat) := if l=0 then get base x e else 0

def row (p : Rates) (d x t : Nat) := line (walk p.plain (d+1) x t)

def total (p : Rates) (d x : Nat) :=
  let f := row p d x
  let last := f d 0 0
  let one := if 1 ≤ d then max (single p.y (f (d-1)) 0 0) (single p.z (f (d-1)) 0 0) else 0
  let two := if 2 ≤ d then single p.y (single p.z (f (d-2))) 0 0 else 0
  max last (max one two)


def accept (p : Rates) (d cap : Nat) (source : Option Nat) : Bool :=
  match source with
  | none => false
  | some w => fieldsOK p.plain d w && decide (total p d w + 1 ≤ cap)

def check (pack : Nat → (Nat → Nat) → Option Nat)
    (H : Nat → Nat → Nat → Nat → Bool → Bool → Nat)
    (peakAt : Nat → Bool → Nat) (n u c : Nat) (i : Bool) (k : Nat) : Bool :=
  let a := proposed n u c 8
  let C := costs n u c
  let cell := fun e =>
    let part := fun o => H c k e 0 i o * peakAt (k+e) o
    ceilRatio (part false + part true) (4*32400^(k+e+1))
  accept (factorsToRates (finalFactors a) u 8) (n-k) (costAt C 8 i k)
    (pack (n-k+1) cell)


end Uniform2754.LateProduct.Axis
