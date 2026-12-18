import Alias29IntegerRun
namespace Alias29.Integer
open FastRows
set_option maxRecDepth 40000
set_option exponentiation.threshold 1300000
def groupDebt (j b s k a c x y tx ty q p D : Nat) (U F : Nat → Nat) : Triple :=
  let t := k+a+c
  let rem := min y (q-t-x)
  let tz := min ty rem
  let d := D^(a+c)
  if t+x+rem≥11 then ⟨ceil (p*plainTail b s k a c U) d*2^(2*tx+tz),0,0⟩
  else
    let m := ceil (p*S) (d*divisor b k a c)
    total3 (fun i => edge j b s k a c i m (fun h => F (tagKey i (t-i) x rem h tx tz))) (t+1)
def firstWidth (u j : Nat) := if j≤1 then u else 16
def rare (u q j k : Nat) (U : Nat → Nat) :=
  let s := start u j
  if q-k<7 then 0 else
  summ (fun c => summ (fun a =>
    if a+c<7 ∨ blocked s a c then 0 else
    ceil (coef (pair 1^(q-k)) a c * plainTail (shape j) s k a c U) (2048^(a+c)))
      (if s≥2 then 1 else q-k-c+1)) (if s=4 then 1 else q-k+1)
def fastStep (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat) :=
  let D := den u j
  let s := start u j
  let n := q-k-x-y-z
  let v := poly n y z ty tz (num u j) D
  let busy := rare u q j k U*2^(3*tx+2*ty+tz)
  let t := total3 (fun c => total3 (fun a =>
    let p := coef v a c
    if p=0 ∨ blocked s a c then ⟨0,0,0⟩ else
    groupDebt j (shape j) s k a c x y tx ty q p D U F)
      (if s≥2 then 1 else min (6-c) (min (n+z) (q-k-x-c))+1))
      (if s=4 then 1 else min 6 (q-k-x)+1)
  finish ⟨busy+t.flat,t.zero,t.many⟩
def fastAt (u q j : Nat) (U F : Nat → Nat) :=
  unfoldKey fun k x y z tx ty tz =>
  canon k fun k => canon x fun x => canon y fun y => canon z fun z =>
  canon tx fun tx => canon ty fun ty => canon tz fun tz =>
    fastStep u q j k x y z tx ty tz U F
def stopAt (q : Nat) := unfoldKey fun k x y z _ _ tz =>
  canon k fun k => canon (q-k-x-y-z) fun l => canon z fun z => canon tz fun tz =>
    terminal 16 q k l z tz
def phase (u q : Nat) : Nat → Nat → Nat
  | 0 => stopAt q
  | d+1 => fastAt (firstWidth u (10-d)) q (10-d)
      (memo (uniform (firstWidth u (11-d)) q d)) (memo (phase (firstWidth u (11-d)) q d))
def launch (u q k : Nat) :=
  if k≥11 then merge (uniform u q 11 k) else memo (phase u q 11) k
def finishAt (u q r : Nat) :=
  summ (fun k => choose q k*(u-1)^(q-k)*((launch u q k >>> (W*r)) % B)) (q+1)
end Alias29.Integer
