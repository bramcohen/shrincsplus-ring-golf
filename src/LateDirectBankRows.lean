import LateDirectBank
import LateDirectTen

namespace Uniform2754.LateProduct.Fast.Bank

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

theorem every_ok {p : Nat → Bool} {n : Nat} (h : every p n = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro k hk
    by_cases e : k = n
    · subst k; exact h.2
    exact ih h.1 k (by omega)

def width (f : Nat) := if f = 2 then 32 else if f = 3 then 64 else 16
def block (f : Nat) := if f = 0 then 0 else if f ≤ 3 then 1 else if f = 4 then 2 else 8

def digit (f k e l : Nat) (i o : Bool) (t s : Nat) :=
  if f = 0 then
    let z := Box.eval 16 0 e l i o t
    let a := (z >>> (15776*k)) &&& (2^15776-1)
    (a >>> (544*s)) &&& (2^544-1)
  else
    let z := Ten.eval (width f) (block f) e l i o t
    let a := (z >>> (2464*k)) &&& (2^2464-1)
    (a >>> (224*s)) &&& (2^224-1)

def compareRow (T : Table) (f k e l : Nat) (i o : Bool) :=
  let r := digit f k e l i o
  check T (fine f k e l i o 0) (r 0) (k+e+l+1) &&
  check T (fine f k e l i o 2) (fun s => r 1 s + r 2 s) (k+e+l+1)

def column (T : Table) (f e l : Nat) (i : Bool) :=
  every (fun k => compareRow T f k e l i false && compareRow T f k e l i true)
    (if f = 0 then 29 else 11-(e+l))

end Uniform2754.LateProduct.Fast.Bank
