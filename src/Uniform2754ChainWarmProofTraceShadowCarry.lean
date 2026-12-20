import Uniform2754ChainWarmProofTraceShadowFold
import Uniform2754ChainWarmProofTraceShadowDigits
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
UNTESTED draft (not built by the author). Build after `ShadowDigits` and `ShadowFold`.

No-carry for the packed `foldAge` bank.  The guards of the stream machine check
`foldAge W q a b 1 k i g F G < large`, which is the evaluation of `foldPoly` at `1`, i.e. the sum
of its coefficients.  Hence every coefficient is `< large = 2^1024`, evaluation at the radix
`2^1024` has no carry, and `Bits.part 1024` returns the coefficient.  This discharges the
hypotheses `h1`/`h2` of `ShadowSample.sample_mono`.
-/

set_option exponentiation.threshold 2048

namespace WarmCore.Intake.Light

open WarmCore.Token WarmCore.Intake Polynomial

theorem coeff_le_eval_one (p : Polynomial Nat) (m : Nat) : p.coeff m ≤ p.eval 1 := by
  by_cases hm : m ≤ p.natDegree
  · rw [eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

#print axioms coeff_le_eval_one

theorem evalL_range (B : Nat) :
    ∀ (n : Nat) (f : Nat → Nat),
      WarmCore.Bits.evalL B ((List.range n).map f) = ∑ i ∈ Finset.range n, f i * B ^ i := by
  intro n
  induction n with
  | zero => intro f; simp [WarmCore.Bits.evalL]
  | succ n ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [WarmCore.Bits.evalL]
    rw [show (f ∘ Nat.succ) = (fun i => f (i + 1)) from rfl, ih, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms evalL_range

theorem eval_eq_evalL (p : Polynomial Nat) (B : Nat) :
    p.eval B = WarmCore.Bits.evalL B ((List.range (p.natDegree + 1)).map p.coeff) := by
  rw [evalL_range, eval_eq_sum_range]

#print axioms eval_eq_evalL

theorem part_eval_coeff (p : Polynomial Nat) (m : Nat) (h : p.eval 1 < 2 ^ 1024) :
    WarmCore.Bits.part 1024 (p.eval (2 ^ 1024)) m = p.coeff m := by
  rw [eval_eq_evalL, WarmCore.Bits.part_evalL]
  · by_cases hm : m < p.natDegree + 1
    · simp [List.getD_eq_getElem?_getD, hm]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [List.getD_eq_getElem?_getD, hm]
  · intro c hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc
    exact lt_of_le_of_lt (coeff_le_eval_one p j) h

#print axioms part_eval_coeff

theorem foldAge_part_coeff (W : Occupancy) (q a b k i g F G m : Nat)
    (h : foldAge W q a b 1 k i g F G < 2 ^ 1024) :
    WarmCore.Bits.part 1024 (foldAge W q a b (2 ^ 1024) k i g F G) m
      = (foldPoly W q a b k i g F G).coeff m := by
  rw [foldAge_eq_eval] at h ⊢
  exact part_eval_coeff _ m h

#print axioms foldAge_part_coeff

end WarmCore.Intake.Light
