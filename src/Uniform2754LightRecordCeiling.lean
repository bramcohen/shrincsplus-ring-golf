import Uniform2754LightRecordCases
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! UNTESTED. The 24 integer charges are in ascending stage order,
three widths per stage. Ticket indices run in reverse order. -/
namespace Uniform2754.LightRecordCeiling
open Finset

private theorem grouped (units : ℕ → ℕ → ℕ) (n : ℕ) :
    ((List.range (3*n)).map fun j => units (j/3) (j%3)).sum =
      ∑ b ∈ range n, ∑ i : Fin 3, units b i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, Fin.sum_univ_three]
    rw [List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, ih]
    rw [show 3*n/3 = n by omega, show 3*n%3 = 0 by omega,
        show (3*n+1)/3 = n by omega, show (3*n+1)%3 = 1 by omega,
        show (3*n+2)/3 = n by omega, show (3*n+2)%3 = 2 by omega]
    simp only [add_assoc] <;> rfl

theorem total_le_ceiling (F : Fin 3 → ℕ → ℚ) (units : ℕ → ℕ → ℕ) (ceiling : ℕ)
    (rows : ∀ i, ∀ p < 8, F i p ≤ (units (7-p) i.val : ℚ) / 10^15)
    (budget : ((List.range 24).map fun j => units (j/3) (j%3)).sum ≤ ceiling * 10^6) :
    ∑ p ∈ range 8, ∑ i, F i p ≤ (ceiling : ℚ) / 10^9 := by
  have h : (∑ b ∈ range 8, ∑ i : Fin 3, units b i.val) ≤ ceiling * 10^6 := by
    rw [← grouped]
    exact budget
  have h' : (∑ b ∈ range 8, ∑ i : Fin 3, (units b i.val : ℚ)) ≤ (ceiling : ℚ) * 10^6 := by
    exact_mod_cast h
  refine le_trans (sum_le_sum fun p hp => sum_le_sum fun i _ => rows i p (mem_range.mp hp)) ?_
  simp only [← Finset.sum_div]
  change (∑ p ∈ range 8, ∑ i : Fin 3, (units (8-1-p) i.val : ℚ)) / 10^15 ≤ _
  rw [Finset.sum_range_reflect (fun b => ∑ i : Fin 3, (units b i.val : ℚ)) 8]
  refine le_trans (div_le_div_of_nonneg_right h' (by positivity : (0:ℚ) ≤ 10^15)) ?_
  exact le_of_eq (by ring)

#print axioms total_le_ceiling
/-- The denominator and numerator tests of one rational charge row. -/
def rowOk (x w s : ℕ × ℕ) (u : ℕ) : Bool :=
  let d := x.2*w.2*s.2
  decide (0 < d ∧ x.1*w.1*s.1*10^15 ≤ u*d)

theorem row_le (x w s : ℕ × ℕ) (u : ℕ) (check : rowOk x w s u = true) :
    ((w.1 : ℚ) / w.2) * (((x.1 : ℚ) / x.2) * ((s.1 : ℚ) / s.2)) ≤ (u : ℚ) / 10^15 := by
  simp only [rowOk, decide_eq_true_eq] at check
  have hp : (0 : ℚ) < (x.2 : ℚ) * w.2 * s.2 := by exact_mod_cast check.1
  rw [← mul_assoc, mul_comm ((w.1 : ℚ) / w.2), div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast check.2

theorem total_of_rows (x : ℕ → ℕ → ℕ × ℕ) (w s : ℕ → ℕ × ℕ)
    (units : ℕ → ℕ → ℕ) (ceiling : ℕ)
    (rows : ((List.range 24).all fun j =>
      rowOk (x (j/3) (j%3)) (w (j%3)) (s (j/3)) (units (j/3) (j%3))) = true)
    (budget : ((List.range 24).map fun j => units (j/3) (j%3)).sum ≤ ceiling * 10^6) :
    (∑ p ∈ range 8, ∑ i : Fin 3,
      (((w i.val).1 : ℚ) / (w i.val).2) *
        ((((x (7-p) i.val).1 : ℚ) / (x (7-p) i.val).2) *
          (((s (7-p)).1 : ℚ) / (s (7-p)).2))) ≤ (ceiling : ℚ) / 10^9 := by
  refine total_le_ceiling (fun i p => (((w i.val).1 : ℚ) / (w i.val).2) *
    ((((x (7-p) i.val).1 : ℚ) / (x (7-p) i.val).2) *
      (((s (7-p)).1 : ℚ) / (s (7-p)).2))) units ceiling ?_ budget
  intro i p hp
  simp only [List.all_eq_true, List.mem_range] at rows
  have r := rows (3*(7-p)+i.val) (by omega)
  rw [show (3*(7-p)+i.val)/3 = 7-p by omega, show (3*(7-p)+i.val)%3 = i.val by omega] at r
  exact row_le _ _ _ _ r

#print axioms total_of_rows
open Uniform2754.LightRecordCases

def stagePair (b : ℕ) : ℕ × ℕ :=
  if b < 7 then (4000 * 1000^(6-b), 3999 * 999^(6-b)) else (1,1)

theorem stagePair_eq (p : ℕ) (hp : p < 8) :
    ((stagePair (7-p)).1 : ℚ) / (stagePair (7-p)).2 = stepOf p := by
  by_cases hz : p = 0
  · subst p
    norm_num [stagePair, stepOf]
  have hb : 7-p < 7 := by omega
  have he : 6-(7-p) = (if p = 7 then 6 else p-1) := by split <;> omega
  simp only [stagePair, if_pos hb, stepOf, if_neg hz, he, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, div_pow, div_mul_div_comm]

def checkedUnits (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (weight : ℕ → ℕ × ℕ) (ceiling : ℕ) : Bool :=
  ((List.range 24).all fun j =>
    rowOk (bill (j/3) (j%3)).1 (weight (j%3)) (stagePair (j/3)) (bill (j/3) (j%3)).2) &&
  decide (((List.range 24).map fun j => (bill (j/3) (j%3)).2).sum ≤ ceiling * 10^6)

theorem checkedUnits_sound (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (weight : ℕ → ℕ × ℕ)
    (ceiling : ℕ) (check : checkedUnits bill weight ceiling = true) :
    (∀ i : Fin 3, ∀ p < 8, (((weight i.val).1 : ℚ) / (weight i.val).2) *
      recordBound (fun a k => (bill (7-k) a.val).1) i p ≤
        ((bill (7-p) i.val).2 : ℚ) / 10^15) ∧
    ((List.range 24).map fun j => (bill (j/3) (j%3)).2).sum ≤ ceiling * 10^6 := by
  simp only [checkedUnits, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at check
  refine ⟨?_, check.2⟩
  intro i p hp
  have h := check.1 (3*(7-p)+i.val) (by omega)
  rw [show (3*(7-p)+i.val)/3 = 7-p by omega, show (3*(7-p)+i.val)%3 = i.val by omega] at h
  have r := row_le _ _ _ _ h
  rw [stagePair_eq p hp] at r
  exact r

#print axioms checkedUnits_sound

/-- All denominators used by the eight ticket comparisons are already
checked in the 24 charge rows, including the reversed endpoints. -/
theorem checkedUnits_pos {bill : ℕ → ℕ → (ℕ × ℕ) × ℕ} {weight : ℕ → ℕ × ℕ} {ceiling : ℕ}
    (check : checkedUnits bill weight ceiling = true) (i : Fin 3) (p : ℕ) (hp : p < 8) :
    0 < (bill (7-p) i.val).1.2 := by
  simp only [checkedUnits, Bool.and_eq_true, List.all_eq_true, List.mem_range] at check
  have h := check.1 (3*(7-p)+i.val) (by omega)
  rw [show (3*(7-p)+i.val)/3 = 7-p by omega, show (3*(7-p)+i.val)%3 = i.val by omega] at h
  simp only [rowOk, decide_eq_true_eq] at h
  apply Nat.pos_of_ne_zero
  intro hz
  have pos := h.1
  rw [hz, zero_mul, zero_mul] at pos
  exact (Nat.lt_irrefl 0) pos

#print axioms checkedUnits_pos
end Uniform2754.LightRecordCeiling
