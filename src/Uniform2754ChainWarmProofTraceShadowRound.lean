import Uniform2754ChainWarmProofTraceShadowRun
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

namespace WarmCore.Intake.Shadow
open Finset

/-- A retained weight is either zero or at least the common lower cutoff L. -/
def Gap (L x : ℚ) := x = 0 ∨ L ≤ x

def inflation (L : ℚ) := L / (L - 1)

variable {L x y : ℚ}

theorem inflation_nonneg (hL : 1 < L) : 0 ≤ inflation L :=
  div_nonneg (by linarith) (by linarith)

theorem retained_le (hL : 1 < L) (hx : 0 ≤ x) (hy : Gap L y)
    (h : y ≤ x + 1) : y ≤ inflation L * x := by
  rcases hy with rfl | hy
  · exact mul_nonneg (inflation_nonneg hL) hx
  rw [inflation, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < L - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ L by linarith)]

theorem sample_le (hL : 1 < L) (hx : Gap L x)
    (hzero : x = 0 → y = 0) (h : y ≤ x + 1) : y ≤ inflation L * x := by
  rcases hx with h0 | hx
  · rw [hzero h0, h0, mul_zero]
  rw [inflation, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < L - 1)]
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ L - 1 by linarith)]

structure LinearRow (σ : Type) where
  count : ℕ
  src : ℕ → σ
  coeff : ℕ → ℚ
  pos : ∀ i, 0 ≤ coeff i

variable {σ τ : Type}

def LinearRow.eval (R : LinearRow σ) (W : σ → ℚ) :=
  ∑ i ∈ range R.count, W (R.src i) * R.coeff i

theorem LinearRow.bound (R : LinearRow σ) {W V : σ → ℚ} {a : ℚ}
    (h : ∀ i, W i ≤ a * V i) : R.eval W ≤ a * R.eval V := by
  unfold eval
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (R.pos i)

theorem LinearRow.gap (R : LinearRow σ) (hL : 1 < L)
    (hc : ∀ i, Gap 1 (R.coeff i)) {W : σ → ℚ} (hw : ∀ i, Gap L (W i)) :
    Gap L (R.eval W) := by
  have term (i : ℕ) : Gap L (W (R.src i) * R.coeff i) := by
    rcases hw (R.src i) with h | h
    · left; rw [h, zero_mul]
    rcases hc i with h' | h'
    · left; rw [h', mul_zero]
    right
    exact h.trans (le_mul_of_one_le_right (by linarith) h')
  unfold eval
  induction range R.count using Finset.induction_on with
  | empty => exact Or.inl sum_empty
  | @insert i s hi ih =>
    rw [sum_insert hi]
    rcases term i with h | h <;> rcases ih with h' | h'
    · left; linarith
    all_goals right; linarith

/-- Interface to the unpacked machine. The exact row splits at the sample
ceiling. A second ceiling occurs after the cube product, before clipping. -/
structure RoundedTrace {size : σ → ℕ} (rows : ℕ → (x : σ) → Row σ size x)
    (τ : Type) (q : ℕ) (L : ℚ) (start : σ → ℚ) where
  state : ℕ → σ → ℚ
  sample : ℕ → τ → ℚ
  age : ℕ → τ → LinearRow σ
  cube : ℕ → σ → LinearRow τ
  factor : ∀ n x W, (rows n x).applyQ q W =
    (cube n x).eval (fun i => (age n i).eval W)
  ageGap : ∀ n i j, Gap 1 ((age n i).coeff j)
  retained : ∀ n x, Gap L (state n x)
  initial : ∀ x, state 0 x ≤ start x + 1
  zero : ∀ n i, (age n i).eval (state n) = 0 → sample n i = 0
  ceilSample : ∀ n i, sample n i ≤ (age n i).eval (state n) + 1
  nonneg : ∀ n i, 0 ≤ sample n i
  ceilFee : ∀ n x, state (n+1) x ≤ (cube n x).eval (sample n) + 1

variable {size : σ → ℕ} {rows : ℕ → (x : σ) → Row σ size x} {q : ℕ} {start : σ → ℚ}

theorem RoundedTrace.bound (T : RoundedTrace rows τ q L start) (hL : 1 < L)
    {a : ℚ} (ha : inflation L ≤ a) (hs : ∀ x, 0 ≤ start x) (n : ℕ) :
    ∀ x, T.state n x ≤ a ^ (2*n+1) * idealRun rows q start n x := by
  have ha0 := (inflation_nonneg hL).trans ha
  induction n with
  | zero =>
    intro x
    simp only [idealRun, Nat.mul_zero, Nat.zero_add, pow_one]
    exact (retained_le hL (hs x) (T.retained 0 x) (T.initial x)).trans
      (mul_le_mul_of_nonneg_right ha (hs x))
  | succ n ih =>
    let V := idealRun rows q start n
    have hsample (i : τ) :
        T.sample n i ≤ (a * a ^ (2*n+1)) * (T.age n i).eval V := by
      have hg := (T.age n i).gap hL (T.ageGap n i) (T.retained n)
      have hz : 0 ≤ (T.age n i).eval (T.state n) := by
        rcases hg with h | h <;> linarith
      rw [mul_assoc]
      exact (sample_le hL hg (T.zero n i) (T.ceilSample n i)).trans
        ((mul_le_mul_of_nonneg_right ha hz).trans
          (mul_le_mul_of_nonneg_left ((T.age n i).bound ih) ha0))
    intro x
    have hz : 0 ≤ (T.cube n x).eval (T.sample n) :=
      sum_nonneg fun i _ => mul_nonneg (T.nonneg n _) ((T.cube n x).pos i)
    change T.state (n+1) x ≤ a ^ (2*(n+1)+1) * (rows n x).applyQ q V
    rw [T.factor, show 2*(n+1)+1 = (2*n+1)+1+1 by omega,
      pow_succ', pow_succ' a (2*n+1), mul_assoc]
    exact (retained_le hL hz (T.retained _ x) (T.ceilFee n x)).trans
      ((mul_le_mul_of_nonneg_right ha hz).trans
        (mul_le_mul_of_nonneg_left ((T.cube n x).bound hsample) ha0))

#print axioms RoundedTrace.bound

/-- Integer ceiling used at the root, sample and unpacked fee digit. -/
theorem ceil_div_upper (m d : ℕ) (hd : 0 < d) :
    (((m + (d - 1)) / d : ℕ) : ℚ) ≤ (m : ℚ) / d + 1 := by
  have h : (m + (d-1)) / d * d ≤ m + d :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  rw [div_add_one (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0),
    le_div_iff₀ (by exact_mod_cast hd : (0 : ℚ) < d)]
  exact_mod_cast h

theorem RoundedTrace.formal_bound {N : ℕ} (hq : q ≤ N) (p : ℚ) (seed : σ → ℕ → ℚ)
    (T : RoundedTrace rows τ q L (fun x => evalK N p q (size x) (seed x)))
    (hL : 1 < L) {a : ℚ} (ha : inflation L ≤ a)
    (hp : 0 ≤ p) (hs : ∀ x d, 0 ≤ seed x d) (n : ℕ) (x : σ) :
    T.state n x ≤ a ^ (2*n+1) * evalK N p q (size x) (formalRun rows N seed n x) := by
  have h := T.bound hL ha (fun i => mul_nonneg (pow_nonneg hp q)
    (sum_nonneg fun d _ => mul_nonneg (hs i d) (Nat.cast_nonneg _))) n x
  rw [← eval_formalRun rows hq p seed n] at h
  exact h

#print axioms ceil_div_upper
#print axioms RoundedTrace.formal_bound

/-- A common inflation for all loads whose individual late cutoffs exceed L.
Take the output row to be the indicator sum for an eligible live count. -/
theorem RoundedTrace.gross_six {N : ℕ} (hq : q ≤ N) (p : ℚ) (seed : σ → ℕ → ℚ)
    {late : ℚ} (T : RoundedTrace rows τ q late (fun x => evalK N p q (size x) (seed x)))
    (hL : 1 < L) (hlate : L ≤ late) (hp : 0 ≤ p) (hs : ∀ x d, 0 ≤ seed x d)
    (gross : LinearRow σ) :
    gross.eval (T.state 6) ≤ inflation L ^ 13 *
      gross.eval (fun x => evalK N p q (size x) (formalRun rows N seed 6 x)) := by
  have ha : inflation late ≤ inflation L := by
    unfold inflation
    rw [div_le_div_iff₀ (by linarith : 0 < late - 1) (by linarith : 0 < L - 1)]
    nlinarith
  exact gross.bound (T.formal_bound hq p seed (hL.trans_le hlate) ha hp hs 6)

#print axioms RoundedTrace.gross_six

end WarmCore.Intake.Shadow
