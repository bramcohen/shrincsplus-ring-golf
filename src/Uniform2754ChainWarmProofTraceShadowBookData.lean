import Uniform2754ChainWarmProofTraceCube16B1
import Uniform2754ChainWarmProofTraceCube16B7

namespace WarmCore.Intake.Shadow
open Proposal
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

/-- Exact (numerator, denominator) for one of the two fee arms at
orientation zero. The final position of the second arm is padding. -/
def fraction16 (first : Bool) (l j u t : Nat) : Nat × Nat :=
  let A := if first then book16_1_0 else book16_7_0
  let B := if first then book16_1_2 else book16_7_2
  let d := den (if first then 255 else 1445) l (u-t) t
  let p := mass A (l-u) (u-t) t 0 1
  let a := mass A (l-u) (u-t) t 0 (-1)
  if j ≤ l then (digit p j - digit a j, d)
  else
    let i := j-(l+1)
    let r := mass B (l-u) (u-t) t 0 1
    let s := mass B (l-u) (u-t) t 0 (-1)
    (if i = l then 0 else digit (r+a) i - digit (s+p) i, 2*d)

def data16 (first : Bool) : Cube := if first then Cube16B1.data else Cube16B7.data

def read16 (l j v : Nat) :=
  if j ≤ l then amount v (2*j)
  else if j-(l+1) = l then 0 else amount v (2*(j-(l+1))+1)

def check16Block (first : Bool) (l u : Nat) : Bool :=
    (List.range (u+1)).all fun t =>
      (List.range (l+1+(l+1))).all fun j =>
        let f := fraction16 first l j u t
        decide (read16 l j (data16 first l u t) ≤ amount (encode f.1 f.2) 0)

def check16 (first : Bool) (l : Nat) : Bool :=
  (List.range (l+1)).all (check16Block first l)

end WarmCore.Intake.Shadow
