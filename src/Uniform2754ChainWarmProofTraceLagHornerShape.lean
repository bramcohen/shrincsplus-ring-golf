import Uniform2754ChainWarmProofTraceLagHornerMid
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial Uniform2754.Small.Packed
set_option maxHeartbeats 220000
set_option maxRecDepth 8000
variable {R : Type} [CommSemiring R]

def hstep (y h : ℕ) (a b v prev x : R) :=
  v*(y+2*x)+2*prev+(if h=0 then a+b*(y+4*x) else if h=1 then 4*b else 0)

def hsum (q L : ℕ) (rich : Bool) (y n t h : ℕ) (x : R) : Deck → R
  | [] => 0
  | item::tail =>
    let a := gsum q L rich n t x item.1
    let b := gsum q L rich (n-1) t x item.2
    let v := hsum q L rich y (n-1) t h x tail
    let prev := if h=0 then 0 else hsum q L rich y (n-1) t (h-1) x tail
    hstep y h a b v prev x

theorem hsum_eval (q L : ℕ) (rich : Bool) (y n t h x : ℕ) (D : Deck) :
    (hsum q L rich y n t h (X : ℕ[X]) D).eval x = hsum q L rich y n t h x D := by
  induction D generalizing n h with
  | nil => simp [hsum]
  | cons r D ih =>
    by_cases z : h=0 <;> by_cases z' : h=1 <;> simp [hsum,hstep,z,z',ih,gsum_eval]

theorem pushH_len (q L y t a b h prev : ℕ) (V : Vector) :
    (pushH q L y t a b h prev V).length = V.length := by
  induction V generalizing h prev <;> simp_all [pushH]

theorem push_len (q L y t : ℕ) (a b : Vector) (D : Rows) :
    (push q L y t a b D).length = D.length := by
  induction D generalizing t <;> simp_all [push]

theorem first_len (q L : ℕ) (rich : Bool) (y n : ℕ) (D : Deck) :
    (firstStage q L rich y n D).length = L+1 := by
  induction D generalizing n <;> simp_all [firstStage,push_len]

theorem push_get (q L y t : ℕ) (a b : Vector) (D : Rows) {j : ℕ} (h : j<D.length) :
    (push q L y t a b D).getD j [] =
      pushH q L y (t+j) (a.getD (t+j) 0) (b.getD (t+j) 0) 0 0 (D.getD j []) := by
  induction D generalizing j t with
  | nil => simp at h
  | cons v V ih =>
    cases j with
    | zero => simp [push,List.getD]
    | succ j =>
      change (push q L y (t+1) a b V).getD j [] = _
      rw [ih _ (by simpa using h),show t+1+j=t+j.succ by omega]
      rfl

theorem first_row_len (q L : ℕ) (rich : Bool) (y n t : ℕ) (D : Deck) (ht : t≤L) :
    ((firstStage q L rich y n D).getD t []).length = L+1-t := by
  induction D generalizing n with
  | nil =>
    simp [firstStage,List.getD,List.getElem?_map,List.getElem?_range,show t<L+1 by omega]
  | cons r D ih =>
    rw [firstStage,push_get _ _ _ _ _ _ _ (by rw [first_len]; omega),pushH_len,ih]

