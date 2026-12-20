import Uniform2754ChainWarmProofTraceShadowRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-! Integer form of a weight-sum invoice (UNTESTED).
`invoice N u q s A = (u-1)^q * sum_{d<=N} A d * (q)_(s+d)` is the integer numerator of
`evalK N ((u-1)/u) q s (A / 2^256)`: `eval_invoice`. `invoice_cap` reduces a `min` of an integer
product and a product of ratios to two integer tests; `invoice_sum` moves a sum of ratios under one
division. Consumer: w7's ShadowPageInvoice, which uses these to reduce `PageProof.group` to integer
tests. -/

namespace WarmCore.Intake.Shadow

open Finset

def invoice (N u q s : ℕ) (A : ℕ → ℕ) : ℕ :=
  (u - 1) ^ q * ∑ d ∈ Finset.range (N + 1), A d * q.descFactorial (s + d)

theorem eval_invoice (N u q s : ℕ) (hu : 1 < u) (A : ℕ → ℕ) :
    evalK N (((u : ℚ) - 1) / u) q s (fun d => (A d : ℚ) / 2 ^ 256)
      = (invoice N u q s A : ℚ) / ((u ^ q * 2 ^ 256 : ℕ) : ℚ) := by
  unfold evalK invoice
  have hu1 : ((u - 1 : ℕ) : ℚ) = (u : ℚ) - 1 := by
    rw [Nat.cast_sub hu.le]; simp
  have hs : ∑ d ∈ Finset.range (N + 1), (A d : ℚ) / 2 ^ 256 * (q.descFactorial (s + d) : ℚ)
      = (∑ d ∈ Finset.range (N + 1), (A d : ℚ) * (q.descFactorial (s + d) : ℚ)) / 2 ^ 256 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hs]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, hu1, Nat.cast_ofNat]
  rw [div_pow, div_mul_div_comm]

theorem invoice_cap {n d a b t k z : ℕ} (hd : 0 < d) (hb : 0 < b)
    (h : k * t ≤ z ∨ a * n + k * (b * d) ≤ z * (b * d)) :
    min ((k : ℚ) * t) (((a : ℚ) / b) * ((n : ℚ) / d) + k) ≤ z := by
  rcases h with h | h
  · refine le_trans (min_le_left _ _) ?_
    exact_mod_cast h
  · refine le_trans (min_le_right _ _) ?_
    have hbd : (0 : ℚ) < (b : ℚ) * d := by positivity
    have h' : (a : ℚ) * n + k * (b * d) ≤ z * (b * d) := by exact_mod_cast h
    rw [div_mul_div_comm, div_add' _ _ _ hbd.ne', div_le_iff₀ hbd]
    linarith

theorem invoice_sum {σ : Type} (I : Finset σ) (A : σ → ℕ) (d : ℚ) :
    (∑ x ∈ I, (A x : ℚ) / d) = ((∑ x ∈ I, A x : ℕ) : ℚ) / d := by
  rw [Nat.cast_sum, Finset.sum_div]

theorem invoice_mono (N u q s : ℕ) {A B : ℕ → ℕ} (h : ∀ d, A d ≤ B d) :
    invoice N u q s A ≤ invoice N u q s B := by
  unfold invoice
  exact Nat.mul_le_mul_left _
    (Finset.sum_le_sum fun d _ => Nat.mul_le_mul_right _ (h d))

theorem invoice_add (N u q s : ℕ) (A B : ℕ → ℕ) :
    invoice N u q s (fun d => A d + B d) = invoice N u q s A + invoice N u q s B := by
  unfold invoice
  rw [← Nat.mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by ring

#print axioms eval_invoice
#print axioms invoice_cap
#print axioms invoice_sum
#print axioms invoice_mono
#print axioms invoice_add

end WarmCore.Intake.Shadow
