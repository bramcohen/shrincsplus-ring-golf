import Uniform2754ChainWarmProofTraceIntake

namespace WarmCore.Intake
open Token
set_option exponentiation.threshold 65536

/-- The row output stores both arms in slots of 1024 bits. -/
abbrev Bank := Nat → Nat → Nat → Nat → Nat → Nat
abbrev Occupancy := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def read (r : Bank) (k i g c F G C : Nat) :=
  Bits.part 1024 (r (k+i) g c G C) (if F = 1 then k+i+1+k else k)

def foldAge (W : Occupancy) (q a b R k i g F G : Nat) :=
  accumulate (fun c => accumulate (fun C =>
      W k i g c F G C * (a^c *
        ((1+4*R)^C * ((1+2*R)^(c-C) * (a+b*R)^(q-(k+i+g+c))))))
      (min c 1+1)) (q-(k+i+g)+1)

/-- The scale cancels after the root. Only the ratio of numerator to denominator
    and the residual degree remain in the division. -/
def cells (W : Occupancy) (q a b : Nat) : Samples := fun k i g F G m =>
  let w := foldAge W q a b large k i g F G
  let d := a^(q-(k+i+g))
  (Bits.part 1024 w m + (d-1))/d

def row (v : Samples) (A B : Cube) (r : Bank) (l i g F G : Nat) :=
  pass l (entries v l i g F G) (A l) (B l) (r l i g F G)
