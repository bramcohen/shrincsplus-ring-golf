import Alias29IntegerBase
-- measurement only, never merge: StrataKtcG1 cee444f0a
set_option debug.skipKernelTC true
section
namespace Alias29.Integer
open FastRows
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000
def shape (j : Nat) := if j<2 then j else if j<8 then 2 else 8
def start (u j : Nat) :=
  if j=0 then 4 else if j=1 then (if u=16 then 3 else if u=32 then 2 else 1) else 0
def num (u b : Nat) := if b=0 then 0 else if b≤2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1
def den (u b : Nat) := if b≤2 then 4096*(u-1) else
  if b=3 then 8192*(u-1) else if b=4 then 131072*(u-1) else 4096
def R : Nat := 2^720
def pair (p : Nat) := 1+p*(R+R^29)
def poly (n y z ty tz p D : Nat) :=
  (1+D/2048*R^29)^(y-ty)*(1+D/1024*R^29)^ty*
  pair (D/2048)^(z-tz)*pair (D/1024)^tz*pair p^n
def coef (v a c : Nat) := (v >>> (720*(a+29*c))) % R
def tagKey (k x y z tx ty tz : Nat) := k+32*(x+32*(y+32*(z+32*(tx+2*(ty+2*tz)))))
def blocked (s a c : Nat) : Bool := decide (s≥2 ∧ a>0 ∨ s=4 ∧ c>0)
def plainTail (b s k a c : Nat) (U : Nat → Nat) :=
  ceil (summ (fun i => scalar b s k a c i * U i) (k+a+c+1)) (divisor b k a c)
def broad (u q j k : Nat) (U : Nat → Nat) :=
  let s := start u j
  summ (fun c => summ (fun a =>
    if blocked s a c then 0 else
    ceil (coef (pair 1^(q-k)) a c * plainTail (shape j) s k a c U) (2048^(a+c)))
      (if s≥2 then 1 else q-k-c+1)) (if s=4 then 1 else q-k+1)
def merge (x : Nat) := x*((B^66-1)/(B-1))
structure Triple where
  flat : Nat
  zero : Nat
  many : Nat
def plus (x y : Triple) : Triple := ⟨x.flat+y.flat,x.zero+y.zero,x.many+y.many⟩
def total3 (f : Nat → Triple) : Nat → Triple
  | 0 => ⟨0,0,0⟩
  | n+1 => plus (total3 f n) (f n)
def finish (x : Triple) :=
  ((rounded x.many+ones*x.flat) <<< W) + ceil x.zero S + x.flat
def lane (n X v : Nat) := ((X*v) >>> (W*n)) % (B^65)
def edge (j b s k a c i p : Nat) (f : Nat → Nat) : Triple :=
  let w := f 0
  let val := w%B
  if k+a+c≥7 ∨ k=0 ∨ i=0 then ⟨ceil (scalar b s k a c i*p*val) S,0,0⟩
  else
    let A := row b s 0 k a c i
    let C := row b s 2 k a c i-A
    let G := mass b s k a c i
    let m := ceil (excess b s k a c i * p * val) S
    let n := 18-a-c
    let v := padded w
    if C=0 ∨ j<8 then ⟨m,p*G*val,p*lane (n+1) (A*B+C) v⟩
    else
      let other := f (if j<10 then 1 else 0)
      let M := summ (fun r => (C >>> (W*r)) % B) 12
      ⟨m,p*(G-M)*val+ceil (p*M*(other%B)) 2,
        p*lane n A v+ceil p 2*lane (n+1) C (padded other)⟩
def group (j b s k a c x y tx ty q p D : Nat) (U F : Nat → Nat) : Triple :=
  let t := k+a+c
  let rem := min y (q-t-x)
  let tz := min ty rem
  let d := D^(a+c)
  if t+x+rem≥11 then ⟨ceil (p*plainTail b s k a c U) d*2^(tx+tz),0,0⟩
  else
    let m := ceil (p*S) (d*divisor b k a c)
    total3 (fun i => edge j b s k a c i m (fun h => F (tagKey i (t-i) x rem h tx tz))) (t+1)
def step (u q j k x y z tx ty tz : Nat) (U F : Nat → Nat) :=
  let D := den u j
  let s := start u j
  let n := q-k-x-y-z
  let v := poly n y z ty tz (num u j) D
  finish (total3 (fun c => total3 (fun a =>
    let p := coef v a c
    if p=0 ∨ blocked s a c then ⟨0,0,0⟩ else
    group j (shape j) s k a c x y tx ty q p D U F)
      (if s≥2 then 1 else min (n+z) (q-k-x-c)+1)) (if s=4 then 1 else q-k-x+1))
end Alias29.Integer
end
section
namespace Alias29.Integer
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000000
def memo (f : Nat → Nat) (n : Nat) := match n with
  | 0 => f 0
  | k+1 => f (k+1)
def unfoldKey (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (v : Nat) :=
  f (v%32) (v/32%32) (v/1024%32) (v/32768%32) (v/1048576%2) (v/2097152%2) (v/4194304%2)
def uniform (u q : Nat) : Nat → Nat → Nat
  | 0 => fun k => ceil (amount k 0 (q-k) 0 false*S) (denom*2048^(q-k))
  | d+1 => fun k => broad u q (10-d) k (memo (uniform u q d))
def staged (u q : Nat) : Nat → Nat → Nat
  | 0 => unfoldKey (fun k x y z _ _ tz => terminal u q k (q-k-x-y-z) z tz)
  | d+1 => unfoldKey (fun k x y z tx ty tz =>
      step u q (10-d) k x y z tx ty tz (memo (uniform u q d)) (memo (staged u q d)))
def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => choose n k*(n-k)/(k+1)
def initial (u q k : Nat) :=
  if k≥11 then merge (uniform u q 11 k) else memo (staged u q 11) k
def run (u q r : Nat) :=
  summ (fun k => choose q k*(u-1)^(q-k)*((initial u q k >>> (W*r)) % B)) (q+1)
end Alias29.Integer
end
section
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
end
section
namespace Alias29.Integer
set_option maxRecDepth 60000
set_option exponentiation.threshold 90000
def lowMask := (B^66-1)/(B-1)*(2^240-1)
def fitsWord (x : Nat) := x &&& lowMask = x
instance (x : Nat) : Decidable (fitsWord x) := by unfold fitsWord;infer_instance
def shapeSafe (q j : Nat) (F : Nat → Nat) :=
  let n := min q 10
  ∀ z ≤ (if 3≤j then n else 0), ∀ y ≤ (if 2≤j then n-z else 0),
  ∀ x ≤ n-z-y, ∀ k ≤ n-z-y-x,
  ∀ tx ≤ (if 9≤j then min 1 x else 0), ∀ ty ≤ (if 10≤j then min 1 y else 0),
    fitsWord (F (tagKey k x y z tx ty 0))
instance (q j : Nat) (F : Nat → Nat) : Decidable (shapeSafe q j F) := by
  unfold shapeSafe;dsimp only;infer_instance
def singleSafe (q : Nat) (f : Nat → Nat) := ∀ k ≤ q, f k < 2^240
instance (q : Nat) (f : Nat → Nat) : Decidable (singleSafe q f) := by unfold singleSafe;infer_instance
end Alias29.Integer
end
#print axioms Alias29.Integer.singleSafe
