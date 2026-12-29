import RetainPacked2752

namespace RetainPacked2752
set_option autoImplicit false
set_option exponentiation.threshold 65536

structure State where
  k : Nat
  x : Nat
  y : Nat
  z : Nat
  tx : Nat
  ty : Nat
  tz : Nat

abbrev Price := Bool → Bool → State → Nat

def step (w : State) (q a i hit : Nat) : State :=
  let rem := min w.y (q-w.x-a)
  ⟨i,a-i,w.x,rem,hit,w.tx,if rem=0 then 0 else w.ty⟩

def withNat (n : Nat) (f : Nat → Nat) :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

def applyState (f : State → Nat) (w : State) :=
  withNat w.k fun k => withNat w.x fun x =>
  withNat w.y fun y => withNat w.z fun z =>
  withNat w.tx fun tx => withNat w.ty fun ty => withNat w.tz fun tz =>
  f ⟨k,x,y,z,tx,ty,tz⟩

def num (u b : Nat) := if b=0 then 0 else if b ≤ 2 then u else
  if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1
def den (u b : Nat) := if b ≤ 2 then 4096*(u-1) else
  if b=3 then 8192*(u-1) else if b=4 then 131072*(u-1) else 4096

def enter (age slot tag : Nat) :=
  if age ≤ 1 then 0
  else if age = 2 then (if slot < 2 ∧ tag ≠ 4 then 0 else 2*tag)
  else if age = 3 then (if slot < 2 then 2*tag else 2)
  else 1

def palette (t n : Nat) (f : Nat → Nat) :=
  let u := min t n
  let o := if t=2 then 1 else 0
  f 1 ^ (n-u) * (f 2 ^ (u-o) * f 4 ^ o)

def eraseThree (t : Nat) := if t=3 then 2 else t

def trim (w : State) (a c : Nat) :=
  if (a=2 ∧ w.ty=3 ∨ a=3 ∧ w.tz=3) ∧ c=2 then 1 else c

/-- The refined gate erases tag three in the palette, then trims its
weight-two factor. The spare factor has the same rate in both lanes. -/
def blockMass (w : State) (u b q E L : Nat) :=
  let D := den u b
  let part := fun a t => 1 + enter a 0 t * (D/4096) * E + enter a 2 t * (D/4096) * L
  let extra := 1 + num u b * E + num u b * L
  1^w.k * 1^w.x *
    palette (eraseThree w.ty) w.y (fun c => part 2 (trim w 2 c)) *
    palette (eraseThree w.tz) w.z (fun c => part 3 (trim w 3 c)) *
    extra^(q-w.k-w.x-w.y-w.z)

def incoming (u b q : Nat) (w : State) (r : Nat) :=
  let R := 1 + blockMass w u b q 1 1
  blockMass w u b q R (R^(q+1)) / R^r % R

def tagCost (q c : Nat) (w : State) (F : State → Nat) (t : Fin 4) (A : Nat) :=
  if A = 0 then 0 else
    add (fun s => pay (read 1363 s A)
      (applyState F (step w q c s (if s=c then 0 else t.val)))) (c+1)

def tags (f : Fin 4 → Nat) := f 0 + f 1 + f 2 + f 3

def cost (C u b q : Nat) (w : State) (i j : Bool) (M : Nat → Nat)
    (F : Price) (n : Nat) :=
  if w.k+w.x+n ≤ q then
    let part := fun h => tags (fun t => tagCost q (w.k+n) w (F h true) t
      (bill C u b q w.k i j M n h t))
    (den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)) * (part true + part false)
  else 0

def roll (C u q : Nat) (F : Price) : Nat → Price
  | 0 => F
  | m+1 => fun i j w =>
    let b := 7-(m+1)
    add (cost C u b q w i j (incoming u b q w) (roll C u q F m)) (q+1)

end RetainPacked2752
