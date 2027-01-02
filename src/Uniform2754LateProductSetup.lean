import Uniform2754LateProductCheckRaw

namespace Uniform2754.LateProduct
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 12000000

def setupOK (C : Witness) (n u c : Nat) : Bool :=
  let p := proposed n u c
  ((List.range 8).all fun j => decide (bankOK (p (j+1)))) &&
  ((List.range 7).all fun j =>
    let a := p (j+1)
    let d := p (j+2)
    (a.P == d.Q) && decide (factorsToRates (ordinaryFactors a d) u (j+1)).plain.fits) &&
  decide (factorsToRates (finalFactors (p 8)) u 8).plain.fits &&
  decide (priceOK n u c C)

def fullOK (C : Witness)
    (dot : Nat → Nat → Nat → Nat → Bool → Nat → Nat → (Bool → Nat) → Option Nat)
    (n u c b : Nat) (i : Bool) (k : Nat) : Bool :=
  let a := proposed n u c b
  let d := proposed n u c (b+1)
  accepts (factorsToRates (ordinaryFactors a d) u b) (n-k) (costAt C b i k)
    (dot n u b k i d.X d.P (C (b+1)))

def firstOK (C : Witness)
    (dotZero : Nat → Nat → Nat → Nat → Nat → (Bool → Nat) → Option Nat)
    (n u c k : Nat) : Bool :=
  let d := proposed n u c 1
  startOK (costAt C 0 false k) (dotZero n u k d.X d.P (C 1))

def lastOK (C : Witness)
    (pack : Nat → (Nat → Nat) → Option Nat)
    (H : Nat → Nat → Nat → Nat → Bool → Bool → Nat)
    (peakAt : Nat → Bool → Nat) (n u c : Nat) (i : Bool) (k : Nat) : Bool :=
  let a := proposed n u c 8
  let cell := fun e =>
    let part := fun o => H c k e 0 i o * peakAt (k+e) o
    ceilRatio (part false + part true) (4*32400^(k+e+1))
  accepts (factorsToRates (finalFactors a) u 8) (n-k) (costAt C 8 i k)
    (pack (n-k+1) cell)

end Uniform2754.LateProduct
