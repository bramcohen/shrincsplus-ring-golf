import Alias29DotRows
import Alias29FlatEdge
namespace Alias29.Integer
open Finset Radix Convolve
open Short2755.Primary.RootGame.Alias29.Reentry (dyad dyadMul dyadCeil ceilUpper)
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 70000
def unmarked (a d : Kernel) (v s p x : ℕ) : Triple :=
  ⟨ceil (x*p*(v%B)) S,p*((∑ j,a j)+∑ j,d j)*(v%B),
   p*lane (18-s+1) (reversed B a*B+reversed B d) (Integer.padded v)⟩
def discounted (a d : Kernel) (v w s p x : ℕ) : Triple :=
  ⟨ceil (x*p*(v%B)) S,p*(∑ j,a j)*(v%B)+ceil (p*(∑ j,d j)*(w%B)) 2,
    p*lane (18-s) (reversed B a) (Integer.padded v) +
    ceil p 2*lane (18-s+1) (reversed B d) (Integer.padded w)⟩
def rowValue (a d : Kernel) (v w s r x : ℕ) (den : ℚ) :=
  dyad (weightedRow a v s r) + dyad (weightedRow d w (s-1) r) / den + (x:ℚ)*dyad (v%B)
theorem payRow {a d : Kernel} {v s p x : ℕ} (hv : narrow v) (hs : s ≤ 6)
    (h : ∑ j, a j ≤ 2^140) (g : ∑ j, d j ≤ 2^140)
    (hz : s=0 → ∀ i, d i = 0) (hp : p*((∑ j, a j)+∑ j, d j) ≤ 2^216)
    (hx : p*x ≤ 2^216) (r : ℕ) (hr : r≤65) :
    Tallied (unmarked a d v s p x) (2^460) ∧
    dyad p*rowValue a d v v s r x 1 ≤ cost (unmarked a d v s p x) r := by
  have e := simpleRow hv hs h g hz hp
  refine ⟨⟨(roundedLimit hv hx).trans (by decide +kernel),
    (wordLimit hv hp).trans (by decide +kernel),
    fun j hj => (e j hj).2.trans (by decide +kernel)⟩,?_⟩
  rw [rowValue,mul_add,cost,add_comm (dyad (unmarked a d v s p x).flat)]
  refine add_le_add (le_of_eq ?_) (roundedCost ..)
  cases r with
  | zero =>
    simp only [weightedRow,readRaw,if_true,unmarked,dyad,Nat.cast_add,Nat.cast_mul]
    ring
  | succ r =>
    simp only [weightedRow,readRaw,Nat.succ_ne_zero,if_false,unmarked,Nat.add_sub_cancel,
      (e r (by omega)).1,dyad,Nat.cast_add,Nat.cast_mul]
    ring
theorem payDouble {a d : Kernel} {v w s p x : ℕ} (hv : narrow v) (hw : narrow w)
    (hs : s ≤ 6) (hn : 0<s) (h : ∑ j, a j ≤ 2^140) (g : ∑ j, d j ≤ 2^140)
    (hp : p*((∑ j, a j)+∑ j, d j) ≤ 2^216) (hx : p*x ≤ 2^216) (r : ℕ) (hr : r≤65) :
    Tallied (discounted a d v w s p x) (2^460) ∧
    dyad p*rowValue a d v w s r x 2 ≤ cost (discounted a d v w s p x) r := by
  have e := doubleRow hv hw hs hn h g hp
  have ha := wordLimit hv ((Nat.mul_le_mul_left p (Nat.le_add_right _ _)).trans hp)
  have hd := wordLimit hw ((Nat.mul_le_mul_left p (Nat.le_add_left _ _)).trans hp)
  refine ⟨⟨(roundedLimit hv hx).trans (by decide +kernel),
    (Nat.add_le_add ha ((ceilLe _ 2 (by decide)).trans hd)).trans (by decide +kernel),
    fun j hj => (e j hj).2.trans (by decide +kernel)⟩,?_⟩
  rw [rowValue,mul_add,cost,add_comm (dyad (discounted a d v w s p x).flat)]
  refine add_le_add ?_ (roundedCost ..)
  cases r with
  | zero =>
    simp only [weightedRow,readRaw,if_true,discounted,dyad,Nat.cast_add,Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add le_rfl (ceilUpper _ 2 (by decide))) (by positivity)) (by positivity))
    simp only [Nat.cast_ofNat,Nat.cast_mul]
    ring
  | succ r =>
    simp only [weightedRow,readRaw,Nat.succ_ne_zero,if_false,discounted,Nat.add_sub_cancel,
      (e r (by omega)).1,dyad,Nat.cast_add,Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ceilUpper p 2 (by decide)) (Nat.cast_nonneg (dot d (unpack B w) (s-1) (r+1)))))
       (Nat.cast_nonneg S)) (Nat.cast_nonneg S))
    simp only [Nat.cast_ofNat]
    ring
#print axioms payRow
#print axioms payDouble
end
end Alias29.Integer
