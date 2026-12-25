import RetryBudget25

/-! Section 3.2. Absolute skip and retry bounds for the honest signing loop.

A skip spends fuel. A retry spends both fuel and a rejection slot. For a skip
probability at most R = 1 − 1/120000 and a retry probability at most 10⁻¹⁰,
the probability of continuing is at most R + 10⁻¹⁰. The retry fraction among
decisive visits is at most 10⁻¹⁰ / (1 − R). These bounds suffice even when
the issue probability is slightly below 1/120000.

The absolute bound in Uniform2754RetryFrames uses 26 slots. Here the
number of slots is a parameter and the two thresholds are sharp for the
recurrence alone. The statement covers failures outside the key event.
Connecting it to an implementation requires bounds on every relevant transition. -/

namespace Short2755.Primary.RootGame.RetryBudget.Absolute
set_option autoImplicit false
set_option exponentiation.threshold 512

def retry : ℚ := 1 / 10^10
def continueRate : ℚ := R + retry
def ratio : ℚ := retry / (1 - R)

theorem ratio_eq : ratio = 3 / 250000 := by decide +kernel

/-- A table indexed by attempts and rejection slots left. -/
structure Bounds (f : ℕ → ℕ → ℚ) : Prop where
  start : ∀ k, f 0 k ≤ 1
  stop : ∀ n, f n 0 ≤ 1
  recurrence : ∀ n k, f (n+1) (k+1) ≤ R * f n (k+1) + retry * f n k

/-- The absolute rates can vary with both counters. -/
theorem Bounds.of_rates {f : ℕ → ℕ → ℚ} (nonneg : ∀ n k, 0 ≤ f n k)
    (start : ∀ k, f 0 k ≤ 1) (stop : ∀ n, f n 0 ≤ 1)
    (step : ∀ n k, ∃ s t : ℚ, s ≤ R ∧ t ≤ 1 / 10^10 ∧
      f (n+1) (k+1) ≤ s * f n (k+1) + t * f n k) : Bounds f := by
  refine ⟨start, stop, ?_⟩
  intro n k
  obtain ⟨s, t, hs, ht, h⟩ := step n k
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hs (nonneg _ _))
    (mul_le_mul_of_nonneg_right ht (nonneg _ _)))

/-- The geometric part for the rejection slots satisfies the transition
exactly when both rates take their upper values. -/
theorem ratio_step (k : ℕ) :
    R * ratio^(k+1) + retry * ratio^k = ratio^(k+1) := by
  have h : R * ratio + retry = ratio := by decide +kernel
  rw [pow_succ', ← mul_assoc, ← add_mul, h]

theorem Bounds.envelope {f : ℕ → ℕ → ℚ} (h : Bounds f) (n k : ℕ) :
    f n k ≤ continueRate^n + ratio^k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero]
    exact (h.start _).trans (le_add_of_nonneg_right (pow_nonneg (by decide +kernel : 0 ≤ ratio) _))
  | succ n ih =>
    cases k with
    | zero =>
      rw [pow_zero]
      exact (h.stop _).trans
        (le_add_of_nonneg_left (pow_nonneg (by decide +kernel : 0 ≤ continueRate) _))
    | succ k =>
      refine (h.recurrence n k).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih _) (by decide +kernel : 0 ≤ R))
        (mul_le_mul_of_nonneg_left (ih _) (by decide +kernel : 0 ≤ retry))).trans_eq ?_
      rw [mul_add, mul_add, add_add_add_comm, ← add_mul, ratio_step, pow_succ' continueRate]
      rfl

/-- Bound the long power with Bernoulli on a block of 2048 attempts,
then combine 64 blocks at a time, as in RetryBudget25. -/
theorem block : continueRate^(2048*64) ≤ 17/50 := by
  let x := 1 - continueRate
  have b := one_add_mul_le_pow (show -2 ≤ x by decide +kernel) 2048
  have p : (continueRate * (1+x))^2048 ≤ 1 :=
    pow_le_one₀ (by decide +kernel) (by decide +kernel)
  rw [mul_pow] at p
  have h : continueRate^2048 ≤ 1 / (1 + (2048 : ℚ) * x) :=
    (le_div_iff₀ (by decide +kernel)).mpr
      ((mul_le_mul_of_nonneg_left b
        (pow_nonneg (by decide +kernel : 0 ≤ continueRate) 2048)).trans p)
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (by decide +kernel : 0 ≤ continueRate) _) h 64).trans
    (by decide +kernel)

/-- The loop using both absolute bounds at equality, with failure upon
exhausting either counter. Its remaining mass issues a signature. -/
def extremal : ℕ → ℕ → ℚ
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, k+1 => R * extremal n (k+1) + retry * extremal n k

theorem extremal_bounds : Bounds extremal where
  start _ := by rw [extremal]
  stop n := by cases n <;> rw [extremal]
  recurrence _ _ := by rw [extremal]

theorem extremal_lower (n k : ℕ) : ratio^k ≤ extremal n k := by
  induction n generalizing k with
  | zero =>
    rw [extremal]
    exact pow_le_one₀ (by decide +kernel) (by decide +kernel)
  | succ n ih =>
    cases k with
    | zero => rw [extremal, pow_zero]
    | succ k =>
      rw [extremal, ← ratio_step]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (by decide +kernel))
        (mul_le_mul_of_nonneg_left (ih _) (by decide +kernel))

/-- An upper bound at the first admissible slot count and an extremal
lower bound one slot earlier give a sharp threshold for every larger fuel. -/
theorem slots_criterion {fuel : ℕ} (hn : 2^25 ≤ fuel) (slots k : ℕ) (target : ℚ)
    (fits : (17/50 : ℚ)^256 + ratio^(k+1) ≤ target)
    (short : target < ratio^k) :
    (∀ f : ℕ → ℕ → ℚ, Bounds f → f fuel slots ≤ target) ↔ k + 1 ≤ slots := by
  constructor
  · intro h
    by_contra small
    have lower : ratio^k ≤ ratio^slots :=
      pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) (by omega)
    exact (not_le_of_gt short)
      (lower.trans ((extremal_lower fuel slots).trans (h extremal extremal_bounds)))
  · intro hk f hf
    refine (hf.envelope fuel slots).trans (le_trans ?_ fits)
    refine add_le_add ?_ (pow_le_pow_of_le_one (by decide +kernel) (by decide +kernel) hk)
    refine (pow_le_pow_of_le_one (by decide +kernel : 0 ≤ continueRate)
      (by decide +kernel) hn).trans ?_
    rw [show (2:ℕ)^25 = 2048 * 64 * 256 by decide +kernel, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by decide +kernel) _) block _

/-- The per-message target of the lost-key assembly. -/
theorem slots_iff {fuel : ℕ} (hn : 2^25 ≤ fuel) (slots : ℕ) :
    (∀ f : ℕ → ℕ → ℚ, Bounds f → f fuel slots ≤ 1 / 2^389) ↔ 24 ≤ slots :=
  slots_criterion hn slots 23 _ (by decide +kernel) (by decide +kernel)

/-- The stronger target from `RetryBudget.frames_tail` needs one more slot. -/
theorem slots_iff_395 {fuel : ℕ} (hn : 2^25 ≤ fuel) (slots : ℕ) :
    (∀ f : ℕ → ℕ → ℚ, Bounds f → f fuel slots ≤ 1 / 2^395) ↔ 25 ≤ slots :=
  slots_criterion hn slots 24 _ (by decide +kernel) (by decide +kernel)

#print axioms ratio_eq
#print axioms Bounds.of_rates
#print axioms ratio_step
#print axioms Bounds.envelope
#print axioms block
#print axioms extremal_bounds
#print axioms extremal_lower
#print axioms slots_criterion
#print axioms slots_iff
#print axioms slots_iff_395
end Short2755.Primary.RootGame.RetryBudget.Absolute
