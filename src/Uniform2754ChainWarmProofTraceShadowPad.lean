import Uniform2754ChainWarmProofTraceShadowAgeRow

namespace WarmCore.Intake.Shadow
open LinearRow Finset

/-- Only the binomial coefficient in this factor depends on q. -/
def ageFactor (q base c C h t j m : ℕ) (ρ : ℚ) : ℚ :=
  if h+t+j = m then
    ((C.choose h * 4^h * ((c-C).choose t * 2^t) * (q-(base+c)).choose j : ℕ) : ℚ) *
      ρ^j else 0

theorem ageFactor_gap (q base c C h t j m : ℕ) {ρ : ℚ} (hρ : 1 ≤ ρ) :
    Gap 1 (ageFactor q base c C h t j m ρ) := by
  unfold ageFactor
  split
  · cases C.choose h * 4^h * ((c-C).choose t * 2^t) * (q-(base+c)).choose j with
    | zero => left; simp
    | succ n =>
      right
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n)
        (one_le_pow₀ hρ)
  · exact Or.inl rfl

theorem ageFactor_nonneg (q base c C h t j m : ℕ) {ρ : ℚ} (hρ : 1 ≤ ρ) :
    0 ≤ ageFactor q base c C h t j m ρ := by
  rcases ageFactor_gap q base c C h t j m hρ with he | he
  · exact he.ge
  · exact zero_le_one.trans he

variable {σ : Type}

/-- A fixed range in both c and j lets the same formal row serve all q ≤ N.
Extra c terms receive zero state mass. Extra j terms have zero binomial. -/
def paddedAge (N q base m : ℕ) {ρ : ℚ} (hρ : 1 ≤ ρ) (src : ℕ → ℕ → σ) : LinearRow σ :=
  batch (fun c => batch (fun C => batch (fun h => batch (fun t => batch (fun j =>
    atom (src c C) (ageFactor q base c C h t j m ρ) (ageFactor_nonneg _ _ _ _ _ _ _ _ hρ))
    (N+1)) (c-C+1)) (C+1)) (min c 1+1)) (N-base+1)

theorem paddedAge_gap (N q base m : ℕ) {ρ : ℚ} (hρ : 1 ≤ ρ) (src : ℕ → ℕ → σ) :
    ∀ i, Gap 1 ((paddedAge N q base m hρ src).coeff i) := by
  apply gap_batch
  intro c _
  apply gap_batch
  intro C _
  apply gap_batch
  intro h _
  apply gap_batch
  intro t _
  apply gap_batch
  intro j _ i
  exact ageFactor_gap _ _ _ _ _ _ _ _ hρ

theorem eval_paddedAge {N q : ℕ} (hq : q ≤ N) (a b k i g F G m : ℕ) (ha : 0 < a)
    (hρ : 1 ≤ (b:ℚ)/a) (pick : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)
    (W : σ → ℚ)
    (hz : ∀ c > q-(k+i+g), ∀ C ≤ min c 1, W (pick k i g c F G C) = 0) :
    (paddedAge N q (k+i+g) m hρ (fun c C => pick k i g c F G C)).eval W =
      (ageRow pick q a b k i g F G m).eval W := by
  simp only [paddedAge, ageRow, eval_batch, eval_atom]
  symm
  refine (sum_congr rfl ?_).trans (sum_subset
    (range_mono (show q-(k+i+g)+1 ≤ N-(k+i+g)+1 by omega)) ?_)
  · intro c hc
    apply sum_congr rfl
    intro C _
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro t _
    refine (sum_congr rfl ?_).trans (sum_subset
      (range_mono (show q-(k+i+g+c)+1 ≤ N+1 by omega)) ?_)
    · intro j hj
      rw [ageCoeff_eq _ _ _ _ _ _ _ _ _ _ ha (Nat.le_of_lt_succ (mem_range.mp hc))
        (Nat.le_of_lt_succ (mem_range.mp hj))]
      rfl
    · intro j _ hj
      simp only [mem_range] at hj
      simp [ageFactor, Nat.choose_eq_zero_of_lt (show q-(k+i+g+c) < j by omega)]
  · intro c _ hc
    simp only [mem_range] at hc
    apply sum_eq_zero
    intro C hC
    simp [hz c (by omega) C (Nat.le_of_lt_succ (mem_range.mp hC))]

#print axioms eval_paddedAge
end WarmCore.Intake.Shadow
