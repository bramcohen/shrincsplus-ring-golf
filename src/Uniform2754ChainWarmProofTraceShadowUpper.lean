import Uniform2754ChainWarmProofTraceShadowRound

namespace WarmCore.Intake.Shadow
open Finset

/-- Outside the triangle s+d ≤ N every supported evaluation vanishes.
No upper coefficient, or even a sign condition, is needed there. -/
def Below (N s : ℕ) (K U : ℕ → ℚ) : Prop := ∀ d, s+d ≤ N → K d ≤ U d

variable {N s r q : ℕ} {K U : ℕ → ℚ}

theorem Below.eval (h : Below N s K U) (hq : q ≤ N) {p : ℚ} (hp : 0 ≤ p) :
    evalK N p q s K ≤ evalK N p q s U := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp q)
  apply sum_le_sum
  intro d _
  by_cases hd : s+d ≤ N
  · exact mul_le_mul_of_nonneg_right (h d hd) (Nat.cast_nonneg _)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q < s+d)]
    simp

/-- A contributing overlap l is at most j. Hence the destination degree
s+d+j-l is never smaller than the source degree s+d. -/
theorem pushK_mono (e : Edge r) (h : Below N e.s K U) :
    Below N r (pushK N e K) (pushK N e U) := by
  intro u hu
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro l hl
  split
  next he =>
    by_cases hj : l ≤ e.j
    · have hb := e.balance
      have hl' := mem_range.mp hl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h d (by omega)) (Nat.cast_nonneg _)) e.nonneg
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hj)]
  · exact le_rfl

variable {σ τ : Type} {size : σ → ℕ} {x : σ}
  {rows : ℕ → (y : σ) → Row σ size y} {seed : σ → ℕ → ℚ}
  {table : ℕ → σ → ℕ → ℚ} {steps : ℕ}

theorem Row.nextK_mono (R : Row σ size x) {A B : σ → ℕ → ℚ}
    (h : ∀ y, Below N (size y) (A y) (B y)) :
    Below N (size x) (R.nextK N A) (R.nextK N B) := by
  intro u hu
  apply sum_le_sum
  intro i _
  exact pushK_mono (R.edge i) (by rw [R.fits]; exact h _) u hu

/-- Each stage may round upwards independently. For a coarsened table the
caller supplies table n x d by looking up the bucket containing x. -/
structure UpperRun (rows : ℕ → (y : σ) → Row σ size y) (N steps : ℕ)
    (seed : σ → ℕ → ℚ) (table : ℕ → σ → ℕ → ℚ) : Prop where
  initial : ∀ y, Below N (size y) (seed y) (table 0 y)
  step : ∀ n < steps, ∀ y, Below N (size y) ((rows n y).nextK N (table n)) (table (n+1) y)

theorem UpperRun.dominates (h : UpperRun rows N steps seed table) (n : ℕ) (hn : n ≤ steps) :
    ∀ y, Below N (size y) (formalRun rows N seed n y) (table n y) := by
  induction n with
  | zero => exact h.initial
  | succ n ih =>
    intro y d hd
    exact ((rows n y).nextK_mono (ih (by omega)) d hd).trans (h.step n hn y d hd)

theorem UpperRun.gross (h : UpperRun rows N steps seed table) (hq : q ≤ N)
    {p a : ℚ} (hp : 0 ≤ p) (ha : 0 ≤ a) (out : LinearRow σ)
    {z : ℚ} (hz : z ≤ a * out.eval (fun y =>
      evalK N p q (size y) (formalRun rows N seed steps y))) :
    z ≤ a * out.eval (fun y => evalK N p q (size y) (table steps y)) := by
  refine hz.trans (mul_le_mul_of_nonneg_left ?_ ha)
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right ((h.dominates steps le_rfl _).eval hq hp) (out.pos i)

#print axioms pushK_mono
#print axioms UpperRun.dominates
#print axioms UpperRun.gross
end WarmCore.Intake.Shadow
