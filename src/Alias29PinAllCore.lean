import Alias29FastRows
namespace Alias29.FastEnd
open FastRows Alphabet
set_option linter.unusedVariables false
def fields (b x y z w : Nat) :=
  let n := cap b+1
  (8 * ((if n ≤ x then cnt b n n n n else 0)) + (
    4 * ((if n ≤ y then cnt b x n n n else 0)) + (
    2 * ((if n ≤ z then cnt b x y n n else 0)) + (
    1 * ((if n ≤ w then cnt b x y z n else 0)) + (
    0)))),
   1 * (cnt b x y z w),
   8 * ((if n ≤ x then cnt b n n n n else 0)) + (
    8 * ((if n ≤ y then cnt b n n n n else 0)) + (
    8 * ((if n ≤ z then cnt b n n n n else 0)) + (
    8 * ((if n ≤ w then cnt b n n n n else 0)) + (
    8 * (cnt b x n n n) + (
    8 * (cnt b n y n n) + (
    8 * (cnt b n n z n) + (
    8 * (cnt b n n n w) + (
    4 * ((if n ≤ y then cnt b n n n n else 0)) + (
    2 * ((if n ≤ z then cnt b n y n n else 0)) + (
    1 * ((if n ≤ w then cnt b n y z n else 0)) + (
    4 * ((if n ≤ z then cnt b n n n n else 0)) + (
    2 * ((if n ≤ w then cnt b n n z n else 0)) + (
    4 * ((if n ≤ w then cnt b n n n n else 0)) + (
    0)))))))))))))),
   1 * (cnt b n y z w) + (
    2 * (cnt b n n z w) + (
    4 * (cnt b n n n w) + (
    8 * (cnt b n n n n) + (
    0)))))
def degree (b x y z w : Nat) :=
  let bit := fun i => if i ≤ cap b then 1 else 0
  bit x + (bit y + (bit z + (bit w + 0)))
def fieldVal (k j b d X x y z w : Nat) : Int :=
  if degree b x y z w=d then
    let a := fields b x y z w
    ((a.1+a.2.1*X)^k * (a.2.2.1+a.2.2.2*X)^j : Nat)
  else 0
def axisCode (n i v : Nat) := 65536^(i*v) + 65536^(i*n)
def projectAll (b : Nat) := acc (fun j =>
  let a := _root_.Alias29.Alphabet.word (lookup b) j
  let n := cap b+1
  axisCode n 1 (digit a 0) * axisCode n 10 (digit a 1) *
    axisCode n 100 (digit a 2) * axisCode n 1000 (digit a 3)) (radix b)
def projChunk (b z w : Nat) :=
  (projectAll b >>> (1600*(z+10*w))) % (2^1600)
def fastMass (b x y z w : Nat) :=
  (projChunk b z w >>> (16*(x+10*y))) % 65536

def evaluate (k j b d X : Nat) :=
  total (fun x => total (fun y => total (fun z => total (fun w =>
    let c := fastMass b x y z w
    if c=0 then 0 else (c:Int)*fieldVal k j b d X x y z w) 10) 10) 10) 10
end Alias29.FastEnd
-- probe orig032 1231
