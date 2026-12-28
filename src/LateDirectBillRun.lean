import LateDirectWire

namespace Uniform2754.LateProduct.Fast.Bank.Run

structure Map where
  forward : Nat → Nat
  reverse : Nat → Nat

structure Charges where
  size : Nat
  fine : Nat → Nat
  pool : Nat → Nat

namespace Charges

def base (A : Charges) (n : Nat) (i : Bool) (k r : Nat) :=
  let d := k+r
  unit n * decode (get A.pool 19 (d*(d+1)+2*k+i.toNat))

def detail (A : Charges) (n p : Nat) (i : Bool) : Option Nat :=
  arg (get A.fine 19 (2*p+i.toNat)) fun code =>
  if code = 0 then none else some (unit n * decode (code-1))

def eligible (a : Nat) (w : State) : Bool :=
  decide (a = 3 ∧ w.k ≤ 3 ∧ w.x ≤ 5 ∧ w.k+w.x+w.y+w.z ≤ 8)

def row (K : Directory) (M : Map) (n p : Nat) := K.row n (get M.reverse 12 p)

def access (A : Charges) (K : Directory) (M : Map) (b n : Nat) (i : Bool) (w : State) :=
  arg (get M.forward 12 (K.rank b 3 w)) fun p =>
  if p < A.size ∧ row K M n p = (3,w) then A.detail n p i else none

def book (A : Charges) (K : Directory) (M : Map) (b n : Nat) : Values :=
  if 8 ≤ b then
    ⟨fun i a w =>
      let v := A.base n i w.k (w.x+w.y+w.z)
      if eligible a w then min v ((A.access K M b n i w).getD v) else v,
     fun i k => A.base n i k (n-k)⟩
  else ⟨fun _ _ _ => 0,fun _ _ => 0⟩

def pooledTest (A : Charges) (n : Nat) (F : Bool → Nat → Nat → Nat) :=
  every (fun k => every (fun r =>
    decide (F false k r ≤ A.base n false k r) &&
    decide (F true k r ≤ A.base n true k r)) (n+1-k)) (n+1)

def detailTest (A : Charges) (K : Directory) (M : Map) (n : Nat) (F : Bool → State → Nat) :=
  every (fun p =>
    let w := (row K M n p).2
    let ok := fun i => compare (A.detail n p i) (fun v => decide (F i w ≤ v))
    ok false && ok true) A.size

end Charges
end Uniform2754.LateProduct.Fast.Bank.Run
