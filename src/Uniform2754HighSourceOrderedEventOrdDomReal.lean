import Uniform2754HighSourceOrderedEventOrdDomNat
import Uniform2754HighSourceOrderedEventOrdDomStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

def Row.val (r : Row) : St → ℝ
  | .E => r.x
  | .O1 => r.y
  | .O2 => r.z

def Matrix.row (m : Matrix) : St → Row
  | .E => m.e
  | .O1 => m.f
  | .O2 => m.m

def Matrix.real (m : Matrix) : Mat := fun i j => (m.row i).val j / G

def rate : ℝ := 8628 / 100000

theorem gpos : 0 < (G : ℝ) := by norm_num [G]

theorem real_nn (m : Matrix) (i j : St) : 0 ≤ m.real i j := by
  have := gpos
  cases j <;> simp only [Matrix.real, Row.val] <;> positivity

theorem matOK_real {v a b : ℕ} {p q : Matrix} (h : matOK v a b p q = true)
    (ha : 0 < a) (i j : St) :
    push rate (v / (G : ℝ)) p.real i j ≤ (b / ((G : ℝ)*a)) * q.real i j := by
  simp only [matOK, Bool.and_eq_true] at h
  have hi : rowOK v a b (p.row i) (q.row i) = true := by
    cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hi
  have hg := gpos
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  cases j <;> simp only [push, off, onSite, Matrix.real, Row.val, add_zero, zero_add, rate]
  · have hh : (((p.row i).x : ℝ) + (p.row i).z)*G*a ≤ ((q.row i).x : ℝ)*b := by
      exact_mod_cast hi.1.1
    field_simp
    linarith only [hh]
  · have hh : ((p.row i).x : ℝ)*8628*v*a ≤ ((q.row i).y : ℝ)*100000*b := by
      exact_mod_cast hi.1.2
    field_simp
    linarith only [hh]
  · have hh : (((p.row i).y : ℝ) + (p.row i).z)*v*a ≤ ((q.row i).z : ℝ)*b := by
      exact_mod_cast hi.2
    field_simp
    linarith only [hh]

theorem exitRow_real {a : ℕ} {p q : Row} (h : exitRow a p q = true) (j : St) :
    (a / (100 : ℝ)) * (p.val j / G) ≤ q.val j / G := by
  simp only [exitRow, Bool.and_eq_true, decide_eq_true_eq] at h
  have hj : p.val j * a ≤ q.val j * 100 := by
    cases j <;> simp only [Row.val]
    · exact_mod_cast h.1.1
    · exact_mod_cast h.1.2
    · exact_mod_cast h.2
  have hg := gpos
  field_simp
  linarith only [hj]

def growth (b : Bool) : ℝ := (numerator b : ℝ) / denominator b

theorem growth_pos (b : Bool) : 0 < growth b := by
  cases b <;> norm_num [growth, numerator, denominator]

theorem growth_end (b : Bool) :
    growth b ^ 980 ≤ (if b then (15 : ℝ) else 102) / 100 := by
  have hh : numerator b ^ 980 * 100 ≤ (if b then 15 else 102) * denominator b ^ 980 := by
    cases b <;> decide +kernel
  have hd : 0 < (denominator b : ℝ) := by cases b <;> norm_num [denominator]
  rw [growth, div_pow, div_le_div_iff₀ (pow_pos hd _) (by norm_num)]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> exact_mod_cast hh

#print axioms matOK_real
#print axioms growth_end
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ChildOrder.Frontier
