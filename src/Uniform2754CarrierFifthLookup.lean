import Uniform2754CarrierShift

/-! Read one entry of a packed grid without evaluating its polynomial. -/
namespace Uniform2754.CarrierPacked
open Polynomial
noncomputable section

def lookup : ℕ → ℕ → ℕ → ℕ
  | 0, v, h => if h = 0 then field v else 0
  | d+1, v, h =>
    let B := 2^(20*2^d)
    if h < 2^d then lookup d (v%B) h
    else lookup d (v/B) (h-2^d)

theorem tree_read (d v h : ℕ) :
    (tree d v).coeff h = lookup d v h ∧ (2^d ≤ h → lookup d v h = 0) := by
  induction d generalizing v h with
  | zero =>
    rw [tree,coeff_C,lookup,pow_zero]
    exact ⟨rfl,fun hh => if_neg (by omega)⟩
  | succ d ih =>
    rw [tree,coeff_add,mul_comm (X^(2^d)),coeff_mul_X_pow',lookup,pow_succ]
    by_cases small : h < 2^d
    · simp only [if_pos small,if_neg (not_le.mpr small),add_zero]
      exact ⟨(ih _ _).1,fun hh => False.elim (by omega)⟩
    · have le := le_of_not_gt small
      simp only [if_neg small,if_pos le,(ih _ _).1,(ih _ _).2 le,zero_add]
      exact ⟨trivial,fun hh => (ih _ _).2 (by omega)⟩

def lookupGrid (d : ℕ) (vs : List ℕ) (t h : ℕ) :=
  match vs[t]? with
  | some v => lookup d v h
  | none => 0

theorem grid_read (d : ℕ) (vs : List ℕ) (t h : ℕ) :
    ((grid d vs).coeff t).coeff h = lookupGrid d vs t h := by
  induction vs generalizing t with
  | nil => simp [grid,lookupGrid]
  | cons v vs ih =>
    cases t with
    | zero =>
      rw [grid,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
      exact (tree_read d v h).1
    | succ t =>
      rw [grid,coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_X_mul]
      exact ih t

#print axioms grid_read
end
end Uniform2754.CarrierPacked
