import RetainFeeNumerator2752

namespace RetainPacked2752
set_option autoImplicit false

def binom (h r : Nat) := descend h r / fact r

def elevate (q d x : Nat) := x * (1024*2^32)^(q-d)

abbrev Panel := Nat → Nat → Nat

def sparse (q p y s r : Nat) (left right : Nat → Bool) (F G : Panel) :=
  add (fun a => add (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      let L := if left a ∧ r ≤ a then binom h r else 0
      let R := if right e ∧ s+r ≤ e then descend (e-s) r else 0
      pay (L*R) (pay (elevate q a (F a h)) (elevate q e (G e j)))
    else 0) (a+1)) (q+1)

def narrowSide (n : Nat) := decide (n ≤ 12)
def wideSide (n : Nat) := decide (12 < n)

def menu (q p y s : Nat) (F G : Bool → Panel) :=
  add (fun r => sparse q p y s r narrowSide narrowSide (F false) (G false)) (q+1) +
    (add (fun r => sparse q p y s r wideSide (fun _ => true) (F true) (G true)) (q+1) +
     add (fun r => sparse q p y s r narrowSide wideSide (F true) (G true)) (q+1))

end RetainPacked2752
