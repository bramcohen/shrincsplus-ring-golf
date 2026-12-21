import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (4) of the ordered branch of the end review (`docs/Uniform2754ChainRepairPhysicalEndReview.md`,
"Physical indexing and accounting order"):

"At 27-32 use the actual load q through 37 and from 54 upward.  In between round up to the first of
40, 44, 49, 53.  ...  For the promotion q to e the exact multiplier is (2048/2045)^(e-q)."

* `indexLoad q`: the load at which the table is read (dates 27..32);
* `promoteFactor q e = (2048/2045)^(e-q)`: the promotion multiplier.

Consumer: the load argument of the ordered half of `Link.OrderedSound` (`OrderedMenu` bounds the load by
53, `OrderedAssignFee` and `OrderedTerminalFee` give the fees at the indexed load).  Nothing else uses it
yet.

No `sorry`.
-/
namespace Uniform2754.OrderedLoad

/-- The load at which the review reads its table at dates 27..32. -/
def indexLoad (q : ℕ) : ℕ :=
  if q ≤ 37 then q else if 54 ≤ q then q else
    if q ≤ 40 then 40 else if q ≤ 44 then 44 else if q ≤ 49 then 49 else 53

/-- The promotion multiplier from load `q` to load `e`. -/
def promoteFactor (q e : ℕ) : ℚ := (2048 / 2045 : ℚ) ^ (e - q)

theorem le_indexLoad (q : ℕ) : q ≤ indexLoad q := by
  unfold indexLoad; split_ifs <;> omega

theorem indexLoad_eq_of_le {q : ℕ} (h : q ≤ 37) : indexLoad q = q := by
  unfold indexLoad; split_ifs <;> omega

theorem indexLoad_eq_of_ge {q : ℕ} (h : 54 ≤ q) : indexLoad q = q := by
  unfold indexLoad; split_ifs <;> omega

theorem indexLoad_mem {q : ℕ} (h1 : 38 ≤ q) (h2 : q ≤ 53) :
    indexLoad q = 40 ∨ indexLoad q = 44 ∨ indexLoad q = 49 ∨ indexLoad q = 53 := by
  unfold indexLoad; split_ifs <;> omega

theorem indexLoad_le_fiftythree {q : ℕ} (h : q ≤ 53) : indexLoad q ≤ 53 := by
  unfold indexLoad; split_ifs <;> omega

theorem indexLoad_mono {q q' : ℕ} (h : q ≤ q') : indexLoad q ≤ indexLoad q' := by
  unfold indexLoad; split_ifs <;> omega

theorem indexLoad_idem (q : ℕ) : indexLoad (indexLoad q) = indexLoad q := by
  by_cases h1 : q ≤ 37
  · rw [indexLoad_eq_of_le h1, indexLoad_eq_of_le h1]
  by_cases h2 : 54 ≤ q
  · rw [indexLoad_eq_of_ge h2, indexLoad_eq_of_ge h2]
  rcases indexLoad_mem (q := q) (by omega) (by omega) with h | h | h | h <;> rw [h] <;>
    first | decide | (unfold indexLoad; norm_num)

theorem promoteFactor_self (q : ℕ) : promoteFactor q q = 1 := by
  unfold promoteFactor; simp

theorem one_le_promoteFactor (q e : ℕ) : 1 ≤ promoteFactor q e := by
  unfold promoteFactor
  first
    | exact one_le_pow₀ (by norm_num)
    | exact one_le_pow_of_one_le (by norm_num) _

theorem promoteFactor_mono {q e e' : ℕ} (h : e ≤ e') : promoteFactor q e ≤ promoteFactor q e' := by
  unfold promoteFactor
  first
    | exact pow_le_pow_right₀ (by norm_num) (by omega)
    | exact pow_le_pow_right (by norm_num) (by omega)

theorem promoteFactor_trans {q e e' : ℕ} (h1 : q ≤ e) (h2 : e ≤ e') :
    promoteFactor q e * promoteFactor e e' = promoteFactor q e' := by
  unfold promoteFactor
  rw [← pow_add]
  congr 1
  omega

#print axioms le_indexLoad
#print axioms indexLoad_mem
#print axioms indexLoad_mono
#print axioms indexLoad_idem
#print axioms one_le_promoteFactor
#print axioms promoteFactor_mono
#print axioms promoteFactor_trans

end Uniform2754.OrderedLoad
