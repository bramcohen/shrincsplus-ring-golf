import Uniform2754LateProductPriceRaw

namespace Uniform2754.LateProduct

/-- Proposals use numerators over 2^22. -/
structure Params where
  X : Nat
  Y : Nat
  Z : Nat
  P : Nat
  Q : Nat
  R : Nat

def upto (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | j+1 => max (upto f j) (f (j+1))

def ceilRatio (x d : Nat) := (x+(d-1))/d

/-- The terminal charge for an upper bound on the number of recent
departures and the three indicators of tagged cohorts. -/
def atProfile (n u c j : Nat) (o : Bool) (r p q z : Nat) :=
  let a := min n (j+r)
  let h := (if o then 1 else 0) + p + q
  rawPrice n u c (min a h) (min a (h + if c=0 then z else 0)) a

def divisor (a : Params) (r p q z : Nat) :=
  a.X^r * a.P^p * a.Q^q * a.R^z

def peak (n u c : Nat) (a : Params) (j : Nat) (o : Bool) :=
  upto (fun r => upto (fun p => upto (fun q => upto (fun z =>
    if p+q+z ≤ r then
      ceilRatio (atProfile n u c j o r p q z * 2^(20 + 22*(r+p+q+z)))
        (divisor a r p q z)
    else 0) 1) 1) 1) n

end Uniform2754.LateProduct
