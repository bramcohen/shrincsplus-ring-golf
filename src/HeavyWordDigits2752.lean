import HeavyWordCoefficient2752
import Uniform2754IncompleteKronecker

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

open Polynomial
variable {R L : Type} [Fintype R] [Fintype L]
  (below : R → R → Fin 4 → Bool) (S : L → Finset (Fin 5))

def total (I : Mask) := ∑ z : R, block below S z I

def factor (z : R) (I : Mask) (a d : Fin 5) (x : ℕ) :=
  if ∀ i ∈ I, i.val ≠ d.val then
    multiplicity a d * lower below z (interval I a d) * x ^ live d
  else 0

def evaluate (I : Mask) (x : ℕ) :=
  ∑ z : R, ∏ l : L, ∑ a ∈ S l, ∑ d : Fin 5, factor below z I a d x

theorem factor_eq (z : R) (I : Mask) (a d : Fin 5) (x : ℕ) :
    factor below z I a d x = (term below z a d I).eval x := by
  by_cases h : permitted I d
  · rw [term,if_pos h,factor,if_pos h]
    simp
  rw [term,if_neg h,factor,if_neg h]
  simp

theorem evaluate_eq (I : Mask) (x : ℕ) :
    evaluate below S I x = (total below S I).eval x := by
  have e (s : Finset L) (g : L → Polynomial ℕ) :
      (∏ l ∈ s, g l).eval x = ∏ l ∈ s, (g l).eval x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,eval_mul,ih]
  simp only [total,evaluate,block,lane,eval_finsetSum,e,factor_eq]

def inclusive (h : ℕ) (I : Mask) :=
  let base := evaluate below S I 1 + 1
  evaluate below S I base / base^h % base

theorem inclusive_eq (h : ℕ) (I : Mask) :
    inclusive below S h I = ∑ z : R, (block below S z I).coeff h := by
  simp only [inclusive,evaluate_eq]
  rw [_root_.Uniform2754.IncompleteKronecker.kron_decode _ _ (Nat.lt_succ_self _) h,
    total,finsetSum_coeff]

#print axioms factor_eq
#print axioms evaluate_eq
#print axioms inclusive_eq
end Words
end
end Uniform2752.Heavy.Middle
