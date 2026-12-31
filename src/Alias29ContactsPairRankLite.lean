import Alias29PinAllCore
namespace Alias29.PairLite
open FastRows
set_option linter.unusedVariables false
abbrev Mask := Fin 4 → Bool
def totalCost (b : Nat) (G : Nat → Nat → Nat → Nat → Int) :=
  total (fun x => total (fun y => total (fun z => total (fun w =>
    let c := FastEnd.fastMass b x y z w
    if c=0 then 0 else (c:Int)*G x y z w) 10) 10) 10) 10
def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k)*fall n k
def starts (u b : Nat) := if b=0 then 4 else if b=1 then
  (if u=16 then 3 else if u=32 then 2 else 1) else 0
def roleCount (m : Mask) (a : Bool) :=
  if a then (if m 2 then 2 else 0)+(if m 3 then 2 else 0)
  else (if m 0 then 2 else 0)+(if m 1 then 2 else 0)
def signAxis (w x : Bool) : Int := if w then if x then 1 else 0 else if x then -1 else 1
variable (b : Nat) (v : Bool) (R : Nat)
def center (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 8*(cnt b n n n n) else 0) + (if n≤y then 4*(cnt b x n n n) else 0) + (if n≤z then 2*(cnt b x y n n) else 0) + (if n≤w then 1*(cnt b x y z n) else 0) + 1*(cnt b x y z w)*R
def offer0 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤x then 16*radix b else 0) + ((if v then 0 else 32*(cnt b x n n n)) +
    ((if n≤y then 8*(cnt b n n n n) else 0) + ((if n≤z then 4*(cnt b n y n n) else 0) + ((if n≤w then 2*(cnt b n y z n) else 0) + (2*(cnt b n y z w)*R + 0)))))
def offer1 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤y then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n y n n)) +
    ((if n≤z then 8*(cnt b n n n n) else 0) + ((if n≤w then 4*(cnt b n n z n) else 0) + (4*(cnt b n n z w)*R + 0))))
def offer2 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤z then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n n z n)) +
    ((if n≤w then 8*(cnt b n n n n) else 0) + (8*(cnt b n n n w)*R + 0)))
def offer3 (x y z w : Nat) :=
  let n := cap b+1
  (if n≤w then 16*radix b else 0) + ((if v then 0 else 32*(cnt b n n n w)) +
    (16*(cnt b n n n n)*R + 0))

def factorAt (lo : Bool) (p : Nat) := if lo then 0 else p
def reserve (m lo : Bool) (b p : Nat) :=
  if m then if lo then 0 else 128*radix b*(16*radix b+p) else 2
def power (n p : Nat) := if n=0 then 1 else p^n
variable (u b k : Nat) (n : Bool → Nat) (v : Bool) (R : Nat) (m d : Mask)

def calcTerm (x y z w : Nat) :=
  let s := starts u b
  let a := offer0 b v R x y z w
  let c := offer1 b v R x y z w
  let e := offer2 b v R x y z w
  let f := offer3 b v R x y z w
  let low := factorAt (decide (0<s)) a + factorAt (decide (1<s)) c
  let high := factorAt (decide (2<s)) e + factorAt (decide (3<s)) f
  let part := reserve (m 0) (decide (0<s)) b a * (reserve (m 1) (decide (1<s)) b c *
    (reserve (m 2) (decide (2<s)) b e * reserve (m 3) (decide (3<s)) b f))
  let h := roleCount m true
  let l := roleCount m false
  fall (n true) h * fall (n false) l *
    (power k (center b R x y z w) * (power (n true-h) high * power (n false-l) low)) * part

def calcOrient (x y z w : Nat) :=
  signAxis (d 0) (decide (x≤cap b)) * (signAxis (d 1) (decide (y≤cap b)) *
    (signAxis (d 2) (decide (z≤cap b)) * signAxis (d 3) (decide (w≤cap b))))
def calcSum :=
  totalCost b fun x y z w =>
    let a := calcOrient b d x y z w
    if a=0 then 0 else a * calcTerm u b k n v R m x y z w

end Alias29.PairLite
-- probe orig032 1231
