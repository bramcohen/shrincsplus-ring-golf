import Uniform2754LateProductRateBox
import Mathlib.Tactic

namespace Uniform2754.LateProduct.Fast.Box
open Alias29 PairLite Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

private theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    FastRows.total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [FastRows.total]
  | succ n ih => rw [FastRows.total, ih, sum_range_succ]

private theorem side_eq (b : ℕ) (a : Bool) (f : ℕ → ℤ) :
    side b a f = ∑ j ∈ range 10, signAxis a (decide (j ≤ FastRows.cap b)) * f j := by
  let n := FastRows.cap b + 1
  have hn : n ≤ 10 := by unfold n FastRows.cap; split_ifs <;> decide
  let g := fun j => signAxis a (decide (j ≤ FastRows.cap b)) * f j
  have lo : ∑ j ∈ range n, g j = ∑ j ∈ range n, signAxis a true * f j := by
    apply sum_congr rfl
    intro j hj
    have h : j ≤ FastRows.cap b := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [g,h]
  have hi : ∑ j ∈ range (10-n), g (n+j) =
      ∑ j ∈ range (10-n), signAxis a false * f (n+j) := by
    apply sum_congr rfl
    intro j _
    have h : ¬ n+j ≤ FastRows.cap b := by unfold n; omega
    simp [g,h]
  change _ = ∑ j ∈ range 10, g j
  conv_rhs => rw [← Nat.add_sub_of_le hn, sum_range_add, lo, hi]
  cases a <;> simp [side, total_eq, signAxis, n, sum_neg_distrib]
  ring

private abbrev flags (i a c r : Bool) : Mask :=
  fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r

private theorem point_eq (u b e : ℕ) (v i a c r : Bool) (z w x y : ℕ) :
    point u b e v i a z w x y =
      let s := starts u b
      let p := offer0 b v Fold.R x y z w
      let q := offer1 b v Fold.R x y z w
      FastEnd.fastMass b x y z w *
        (reserve i (decide (0<s)) b p * reserve a (decide (1<s)) b q) *
        base u b e v x y z w (e-roleCount (flags i a c r) false) := by
  have pick (g : ℕ → ℕ) :
      (if i then if a then g (e-4) else g (e-2) else if a then g (e-2) else g e) =
        g (e-roleCount (flags i a c r) false) := by cases i <;> cases a <;> rfl
  by_cases h : FastEnd.fastMass b x y z w = 0
  · simp only [point,h,if_true,zero_mul]
  simp only [point, h, if_false, pick]

private theorem inner_eq (u b e : ℕ) (v i a c r o : Bool) (z w : ℕ) :
    signAxis o (decide (w ≤ FastRows.cap b)) * (signAxis r (decide (z ≤ FastRows.cap b)) *
      inner u b e v i a c z w) =
      Fold.inner u b e v (flags i a c r) (flags a c r o) z w := by
  simp only [inner, side_eq, Fold.inner, total_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [point_eq u b e v i a c r]
  have eq : calcOrient b (flags a c r o) x y z w =
      signAxis a (decide (x ≤ FastRows.cap b)) * (signAxis c (decide (y ≤ FastRows.cap b)) *
      (signAxis r (decide (z ≤ FastRows.cap b)) * signAxis o (decide (w ≤ FastRows.cap b)))) := rfl
  simp only [eq, base, show flags i a c r 0 = i by rfl, show flags i a c r 1 = a by rfl,
    Nat.cast_mul]
  by_cases h : FastEnd.fastMass b x y z w = 0
  · simp only [h, if_true, Nat.cast_zero, zero_mul, mul_zero]
  simp only [h, if_false]
  have skip (s n p : ℤ) : (if n=0 then 0 else s*(n*p)) = s*(n*p) := by
    split <;> simp_all only [zero_mul, mul_zero]
  rw [skip]
  ring

private theorem gather_eq (u b e l : ℕ) (v i a c r o : Bool) :
    gather u b e l v i a c r o =
      Fold.gather u b e l v (flags i a c r) (flags a c r o) := by
  simp only [gather, Fold.gather, side_eq, total_eq, mul_sum]
  simp only [← show flags i a c r = (fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r) by rfl]
  split
  · rfl
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [← inner_eq u b e v i a c r o z w]
  simp only [mul_ite, mul_zero, mul_assoc]

theorem eval_eq (u b e l : ℕ) (i o : Bool) (t : ℕ) :
    eval u b e l i o t = Fold.eval u b e l i o t := by
  simp only [eval, Fold.eval, quote, Fold.quote, gather_eq]

#print axioms eval_eq
end Uniform2754.LateProduct.Fast.Box
