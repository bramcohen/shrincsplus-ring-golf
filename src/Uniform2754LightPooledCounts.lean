import Uniform2754LightCountPrefix

/-! UNTESTED. At fixed y,tx,ty all last counts and last tags use the
same projected prices. Pool their weighted arrival digits first. -/
namespace Uniform2754.LightCountBill
open Uniform2754.LightCost

def pooledDigit (q k x : Nat) (ordinary : Labels) (wild : Nat) (T : Counts)
    (y a c n e : Nat) :=
  sumTo (fun z => sumTo (fun d =>
    let v := ordinary y z a c d + wild
    if v == 0 then 0 else v * T y z c d n e)
    (if z == 0 then 1 else 2)) (q+1-k-x-y)

def pooledSum (D R q k x : Nat) (ordinary : Labels) (wild : Nat)
    (T : Counts) (W : Prices) :=
  sumTo (fun y => sumTo (fun a => sumTo (fun c =>
    pass D R q k x y a c (pooledDigit q k x ordinary wild T y a c) W)
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)) (q+1-k-x)

def retainedSum (q k x : Nat) (v : Nat → Nat → Nat → Nat) :=
  sumTo (fun y => sumTo (fun a => sumTo (v y a)
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)) (q+1-k-x)

private theorem sumBound (f g : Nat → Nat) (n : Nat) (le : ∀ j < n, f j ≤ g j) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumTo, sumTo]
    exact Nat.add_le_add (ih fun j hj => le j (by omega)) (le n (by omega))

theorem pooledSum_le (D R q k x : Nat) (ordinary : Labels) (wild : Nat)
    (T : Counts) (W : Prices) (v : Nat → Nat → Nat → Nat)
    (rows : ∀ y < q+1-k-x, ∀ a < (if x == 0 then 1 else 2), ∀ c < (if y == 0 then 1 else 2),
      pass D R q k x y a c (pooledDigit q k x ordinary wild T y a c) W ≤ v y a c) :
    pooledSum D R q k x ordinary wild T W ≤ retainedSum q k x v := by
  unfold pooledSum retainedSum
  exact sumBound _ _ _ fun y hy => sumBound _ _ _ fun a ha =>
    sumBound _ _ _ (rows y hy a ha)

#print axioms pooledSum_le
#print axioms pooledSum
end Uniform2754.LightCountBill
