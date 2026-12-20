import Uniform2754ChainWarmProofTraceShadowRound
import Mathlib.Tactic.FieldSimp

namespace WarmCore.Intake.Shadow

/-- One term of the age polynomial. Here base = k+i+g. Of the m arrivals,
h and t come from the two old c-class factors, j from the untouched items. -/
structure AgeTerm where
  base : ℕ
  c : ℕ
  flag : ℕ
  h : ℕ
  t : ℕ
  j : ℕ
  valid : h + t ≤ c

namespace AgeTerm

def flags (z : AgeTerm) : ℕ :=
  z.flag.choose z.h * 4 ^ z.h * ((z.c-z.flag).choose z.t * 2 ^ z.t)

def dest (z : AgeTerm) := z.base + z.h + z.t + z.j

def coeff (z : AgeTerm) (q : ℕ) (ρ : ℚ) : ℚ :=
  ((z.flags * (q-(z.base+z.c)).choose z.j : ℕ) : ℚ) * ρ ^ z.j

theorem gap (z : AgeTerm) (q : ℕ) {ρ : ℚ} (hρ : 1 ≤ ρ) : Gap 1 (z.coeff q ρ) := by
  unfold coeff
  cases z.flags * (q-(z.base+z.c)).choose z.j with
  | zero => left; simp
  | succ n =>
    right
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos n)
      (one_le_pow₀ hρ)

def edge (z : AgeTerm) {ρ w : ℚ} (hρ : 1 ≤ ρ) (hw : 0 ≤ w) : Edge z.dest where
  s := z.base + z.c
  j := z.j
  drop := z.c - (z.h + z.t)
  balance := by unfold dest; have := z.valid; omega
  scale := (z.flags : ℚ) * ρ ^ z.j * w / z.j.factorial
  nonneg := div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by linarith) _)) hw) (Nat.cast_nonneg _)

/-- w absorbs the feed and cube multipliers, which do not depend on q. -/
theorem eval_edge (z : AgeTerm) {ρ w : ℚ} (hρ : 1 ≤ ρ) (hw : 0 ≤ w)
    {q N : ℕ} (hq : q ≤ N) (p : ℚ) (K : ℕ → ℚ) :
    evalK N p q z.dest (pushK N (z.edge hρ hw) K) =
      evalK N p q (z.base + z.c) K * z.coeff q ρ * w := by
  rw [eval_push hq]
  simp only [edge, coeff, Nat.cast_mul]
  have hf : (z.j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- Divide a term of foldAge by the common sample denominator before rounding. -/
theorem normalize (z : AgeTerm) (q : ℕ) (a b : ℚ) (ha : a ≠ 0)
    (hs : z.base + z.c ≤ q) (hj : z.j ≤ q - (z.base + z.c)) :
    a ^ z.c * ((z.flags * (q-(z.base+z.c)).choose z.j : ℕ) : ℚ) *
      a ^ (q-(z.base+z.c)-z.j) * b ^ z.j / a ^ (q-z.base) = z.coeff q (b/a) := by
  have he : q-z.base = z.c + (q-(z.base+z.c)-z.j) + z.j := by omega
  rw [he, pow_add, pow_add, coeff, div_pow]
  field_simp

end AgeTerm
#print axioms AgeTerm.eval_edge
#print axioms AgeTerm.normalize
#print axioms AgeTerm.gap

/-- The root occupies offset zero. D includes the digit, the fixed scale and
any q-independent eligibility mask. -/
def rootK (u m : ℕ) (D : ℚ) (d : ℕ) : ℚ :=
  if d = 0 then D / ((m.factorial : ℚ) * ((u : ℚ)-1)^m) else 0

theorem rootK_nonneg {u : ℕ} (hu : 1 < u) (m : ℕ) {D : ℚ} (hD : 0 ≤ D) (d : ℕ) :
    0 ≤ rootK u m D d := by
  unfold rootK
  split
  · exact div_nonneg hD (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hu.le)) _))
  · exact le_rfl

theorem eval_rootK (N q m u : ℕ) (hu : 1 < u) (D : ℚ) :
    evalK N (((u : ℚ)-1)/u) q m (rootK u m D) =
      (q.choose m : ℚ) * ((u : ℚ)-1) ^ (q-m) * D / (u : ℚ)^q := by
  simp only [evalK, rootK, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    Nat.zero_lt_succ, if_true, Nat.add_zero]
  by_cases hm : m ≤ q
  · have hu' : 1 < (u : ℚ) := by exact_mod_cast hu
    have h0 : (u : ℚ) ≠ 0 := by linarith
    have h1 : (u : ℚ)-1 ≠ 0 := by linarith
    have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [div_pow]
    field_simp
    linear_combination -D * root_shape u q m hm
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hm),
      Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hm)]

#print axioms eval_rootK
end WarmCore.Intake.Shadow
