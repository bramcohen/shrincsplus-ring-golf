import HonestCostTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Alt131

/-! Section 3.3. One block is charged per offer, up to and including
the first accepted answer or the last draw at the cap. The same tape
can be used to compare two acceptance rules sample by sample. -/

namespace Uniform2752.Offers
open Alias29.Contest ShrincsGolf Finset
open scoped BigOperators
set_option autoImplicit false

variable {X : Type} [DecidableEq X] {small large : Finset X}

/-- Number of offers actually charged on a finite tape. -/
def used (hit : Finset X) : (n : Nat) → (Fin n → X) → Nat
  | 0, _ => 0
  | n+1, tape => 1 + if tape 0 ∈ hit then 0 else used hit n (fun i => tape i.succ)

theorem used_le (hit : Finset X) (n : Nat) (tape : Fin n → X) :
    used hit n tape ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [used]
    have := ih (fun i => tape i.succ)
    split <;> omega

theorem used_mono (sub : small ⊆ large) (n : Nat) (tape : Fin n → X) :
    used large n tape ≤ used small n tape := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [used, used]
    by_cases h : tape 0 ∈ large
    · rw [if_pos h]
      omega
    · rw [if_neg h, if_neg (mt (@sub _) h)]
      exact Nat.add_le_add_left (ih _) _

theorem used_miss (hit : Finset X) (n : Nat) (tape : Fin n → X)
    (miss : ∀ i, tape i ∉ hit) : used hit n tape = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [used, if_neg (miss 0), ih _ (fun i => miss i.succ), Nat.add_comm]

variable [Fintype X] [Nonempty X]

noncomputable def price (r : ℝ) (hit : Finset X) (n : Nat) : ℝ :=
  𝔼 tape, r ^ used hit n tape

noncomputable def mass (hit : Finset X) : ℝ := (hit.card : ℝ) / Fintype.card X

/-- A larger acceptance set strictly reduces the expected price as soon
as two draws are available. A constant tape witnesses the strict gap. -/
theorem price_lt {r : ℝ} (hr : 1 < r) (sub : small ⊂ large) {n : Nat} (hn : 2 ≤ n) :
    price r large n < price r small n := by
  obtain ⟨a, ha, miss⟩ := exists_of_ssubset sub
  rw [price, price, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply div_lt_div_of_pos_right _ (by exact_mod_cast (Fintype.card_pos (α := Fin n → X)))
  refine sum_lt_sum (fun tape _ => pow_le_pow_right₀ hr.le (used_mono sub.1 n tape))
    ⟨fun _ => a, mem_univ _, ?_⟩
  apply pow_lt_pow_right₀ hr
  rw [used_miss small _ _ (fun _ => miss)]
  cases n with
  | zero => omega
  | succ n => rw [used, if_pos ha]; omega

/-- Expose just the head of the tape. A hit charges one offer even if
the expected number of further offers is zero. -/
theorem price_step (r : ℝ) (hit : Finset X) (n : Nat) :
    price r hit (n+1) = r * (mass hit + (1 - mass hit) * price r hit n) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  let f (tape : Fin (n+1) → X) := r ^ used hit (n+1) tape
  have eq := Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl)
  have prob : (𝔼 a, if a ∈ hit then (1 : ℝ) else 0) = mass hit := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, mass]
    simp
  change (𝔼 tape, f tape) = _
  rw [← eq, ← univ_product_univ, expect_product]
  calc
    _ = 𝔼 a, r * (price r hit n +
        (if a ∈ hit then 1 else 0) * (1 - price r hit n)) := by
      apply expect_congr rfl
      intro a _
      simp only [Function.comp_apply, f, used, e, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.cons_zero, Fin.cons_succ, pow_add, pow_one, ← mul_expect]
      by_cases h : a ∈ hit <;> simp [h, price]
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, Fintype.expect_const, ← expect_mul, prob]
      ring

/-- Exact finite-cap correction to the geometric multiplier. Keeping the
denominator on the left avoids any convergence assumption. -/
theorem price_identity (r : ℝ) (hit : Finset X) (n : Nat) :
    let q := r * (1 - mass hit)
    (1 - q) * price r hit n = r * mass hit - q^n * (r - 1) := by
  dsimp only
  induction n with
  | zero => simp [price, used]; ring
  | succ n ih =>
    rw [price_step, pow_succ]
    linear_combination (r * (1 - mass hit)) * ih

/-- Upper-bound the exact contest rate by the rational rate used for SR.
The two-term Taylor bound suffices at the signing budget. -/
theorem rate_le : blockRate BUDGET_SIGN ≤ (Alt131.ZR : ℝ) := by
  rw [blockRate, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (by positivity : 0 ≤ (16 : ℝ) / BUDGET_SIGN)
  refine (Real.exp_le_exp.mpr h).trans ?_
  unfold BUDGET_SIGN
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 2) (by decide)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial, Alt131.ZR]

#print axioms used_le
#print axioms used_mono
#print axioms used_miss
#print axioms price_lt
#print axioms price_step
#print axioms price_identity
#print axioms rate_le
end Uniform2752.Offers
