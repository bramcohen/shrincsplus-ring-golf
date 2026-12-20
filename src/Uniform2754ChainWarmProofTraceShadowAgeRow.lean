import Uniform2754ChainWarmProofTraceShadowAgeDigits
import Uniform2754ChainWarmProofTraceShadowBatch

namespace WarmCore.Intake.Shadow
open LinearRow Finset Token
set_option exponentiation.threshold 2048

def ageCoeff (q a b base c C h t j m : ℕ) : ℚ :=
  if h+t+j = m then (ageWeight q a b base c C h t j : ℚ) / ↑(a^(q-base) : ℕ) else 0

theorem ageCoeff_nonneg (q a b base c C h t j m : ℕ) :
    0 ≤ ageCoeff q a b base c C h t j m := by
  unfold ageCoeff
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Even when the base exceeds q the c=0 term has a well-defined
normalization, since the untouched population is then zero. -/
theorem ageCoeff_eq (q a b base c C h t j m : ℕ)
    (ha : 0 < a) (hc : c ≤ q-base) (hj : j ≤ q-(base+c)) :
    ageCoeff q a b base c C h t j m =
      if h+t+j = m then
        ((C.choose h * 4^h * ((c-C).choose t * 2^t) * (q-(base+c)).choose j : ℕ) : ℚ)
        * ((b : ℚ) / a)^j else 0 := by
  unfold ageCoeff
  split
  · have he : q-base = c+(q-(base+c)-j)+j := by omega
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [he, pow_add, pow_add]
    simp only [ageWeight, Nat.cast_mul, Nat.cast_pow, div_pow]
    field_simp
  · rfl

theorem ageCoeff_gap (q a b base c C h t j m : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hc : c ≤ q-base) (hj : j ≤ q-(base+c)) :
    Gap 1 (ageCoeff q a b base c C h t j m) := by
  rw [ageCoeff_eq _ _ _ _ _ _ _ _ _ _ ha hc hj]
  split
  · cases C.choose h * 4^h * ((c-C).choose t * 2^t) * (q-(base+c)).choose j with
    | zero => left; simp
    | succ n =>
      right
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n)
        (one_le_pow₀ ((one_le_div (by exact_mod_cast ha : (0:ℚ) < a)).mpr
          (by exact_mod_cast hab)))
  · exact Or.inl rfl

variable {σ : Type} (pick : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ)

def ageRow (q a b k i g F G m : ℕ) : LinearRow σ :=
  batch (fun c => batch (fun C => batch (fun h => batch (fun t => batch (fun j =>
    atom (pick k i g c F G C) (ageCoeff q a b (k+i+g) c C h t j m)
      (ageCoeff_nonneg _ _ _ _ _ _ _ _ _ _))
    (q-(k+i+g+c)+1)) (c-C+1)) (C+1)) (min c 1+1)) (q-(k+i+g)+1)

theorem ageRow_gap (q a b k i g F G m : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ u, Gap 1 ((ageRow pick q a b k i g F G m).coeff u) := by
  apply gap_batch
  intro c hc
  apply gap_batch
  intro C _
  apply gap_batch
  intro h _
  apply gap_batch
  intro t _
  apply gap_batch
  intro j hj u
  exact ageCoeff_gap _ _ _ _ _ _ _ _ _ _ ha hab (by omega) (by omega)

theorem eval_ageRow (q a b k i g F G m : ℕ) (W : Occupancy) (w : σ → ℚ)
    (hw : ∀ k i g c F G C, w (pick k i g c F G C) = (W k i g c F G C : ℚ))
    (fit : foldAge W q a b 1 k i g F G < large) :
    (ageRow pick q a b k i g F G m).eval w = exactSample W q a b k i g F G m := by
  rw [exactSample, part_age _ _ _ _ _ _ _ _ _ _ fit]
  simp only [ageRow, eval_batch, eval_atom, hw, ageDigit, ageSum, Nat.cast_sum,
    Finset.sum_div, ageCoeff, apply_ite Nat.cast, Nat.cast_mul, Nat.cast_zero,
    ite_div, zero_div, mul_ite, mul_zero, mul_div_assoc]

#print axioms ageRow_gap
#print axioms eval_ageRow
end WarmCore.Intake.Shadow
