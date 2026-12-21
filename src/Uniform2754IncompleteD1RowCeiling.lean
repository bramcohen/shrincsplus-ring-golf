import Uniform2754IncompleteSideDigitVec
import Uniform2754IncompleteD1LaneSum

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (digitVec vecDigit roundUp roundUpEq weightedLaneSum Below)

def rowCeil (w n k s x : ℕ) := roundUp w n k s (x % 2^(n*w))

theorem rowCeilEq {w n k s x : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (room : ∀ d < n, digit w d x + (2^s-1) < 2^(k+s)) (i : ℕ) (hi : i < n) :
    digit w i (rowCeil w n k s x) = (digit w i x + (2^s-1)) / 2^s := by
  rw [rowCeil,←vecDigit,roundUpEq hw hk room]
  apply digitVec _ hi
  intro d hd
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ w))
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
  exact room d hd

theorem rowCeilLe {w n k s x : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (room : ∀ d < n, digit w d x + (2^s-1) < 2^(k+s)) (i : ℕ) (hi : i < n) :
    digit w i x ≤ 2^s * digit w i (rowCeil w n k s x) := by
  rw [rowCeilEq hw hk room i hi]
  have h := Nat.mod_lt (digit w i x + (2^s-1)) (by positivity : 0 < (2:ℕ)^s)
  have e := Nat.mod_add_div (digit w i x + (2^s-1)) (2^s)
  omega

theorem rowCeilSum {α : Type} {w n k s B : ℕ} (hw : 0 < w) (hk : k+s ≤ w)
    (A : Finset α) (a x : α → ℕ) (src : ∀ j ∈ A, Below w B (x j))
    (room : (∑ j ∈ A, a j) * B + (2^s-1) < 2^(k+s)) (i : ℕ) (hi : i < n) :
    (∑ j ∈ A, a j * digit w i (x j)) ≤
      2^s * digit w i (rowCeil w n k s (∑ j ∈ A, a j * x j)) := by
  have cap (d : ℕ) : (∑ j ∈ A, a j * digit w d (x j)) + (2^s-1) < 2^(k+s) := by
    rw [sum_mul] at room
    exact lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun j hj =>
      Nat.mul_le_mul_left _ (src j hj d).le) _) room
  have bound (d : ℕ) : (∑ j ∈ A, a j * digit w d (x j)) < 2^w :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right _ _) (cap d))
      (Nat.pow_le_pow_right (by decide) hk)
  rw [←weightedLaneSum A a x w bound i]
  apply rowCeilLe hw hk _ i hi
  intro d _
  rw [weightedLaneSum A a x w bound]
  exact cap d

#print axioms rowCeilSum
end Uniform2754.D1.Fresh
