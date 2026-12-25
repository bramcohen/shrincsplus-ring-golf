import RetryWindowRates
import SignLoopTermination

/-! §§3.2 and 3.7. Compare the exact retry table with the public
uncapped cycle allowance. These are tests of two upper bounds. A
signer still needs its actual averaged rates and execution costs. -/

namespace Uniform2752.RetryH
open Alias29 Alias29.U2752.SignLoop ShrincsGolf
set_option autoImplicit false

variable {s r : ℚ} {finish : ℕ}

/-- Smaller weights inherit the conclusion, including between grid
points. An additional attempt cannot increase H. -/
theorem more_fuel (hs : 0 ≤ s) (hr : 0 ≤ r) (small : s+r ≤ 1)
    {n m : ℕ} (more : n ≤ m) (k : ℕ) : H s r m k ≤ H s r n k := by
  have step (i j : ℕ) : H s r (i+1) j ≤ H s r i j := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simpa only [H_succ,H_zero_left,mul_one] using small
    | succ i ih =>
      cases j with
      | zero => simp
      | succ j =>
        conv_lhs => rw [H_succ]
        conv_rhs => rw [H_succ]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hs)
          (mul_le_mul_of_nonneg_left (ih _) hr)
  induction more with
  | refl => exact le_rfl
  | step _ ih => exact (step _ _).trans ih

theorem standard_tail (hs : 0 ≤ s) (skip : s ≤ 1 - 1/120000)
    (hr : 0 ≤ r) (retry : r ≤ 1/10^10) {n k : ℕ} (hn : 32899072 ≤ n) (hk : 25 ≤ k) :
    H s r n k ≤ 1/2^395 :=
  (monotone hs hr skip retry n k).trans
    ((more_fuel (s := baseline) (r := 1/10^10) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hn k).trans ((standard_iff 251 k).mpr ⟨le_rfl,hk⟩))

theorem improved_tail (hs : 0 ≤ s) (skip : s ≤ 1 - 1/81920)
    (hr : 0 ≤ r) (retry : r ≤ 26/10^12) {n k : ℕ} (hn : 22544384 ≤ n) (hk : 21 ≤ k) :
    H s r n k ≤ 1/2^395 :=
  (monotone hs hr skip retry n k).trans
    ((more_fuel (s := improved) (r := 26/10^12) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hn k).trans ((retry26_iff 172 k).mpr ⟨le_rfl,hk⟩))

/-- Exact affine form once there are at least as many attempts as
slots. Retain the minimum for the remaining cases. -/
theorem cycles (hf : finish ≤ Cycles.onceAux) (n k : ℕ) :
    (reference finish).cycles n k = 168623328 + 250*n + 1958103205 * min n k := by
  rw [reference_eq hf, Cycles.sign,
    show Cycles.once = 491160 by decide +kernel,
    show Cycles.onceAux = 104772528 by decide +kernel,
    show Cycles.attempt = 7431667 by decide +kernel,
    show Cycles.attemptAux = 991986495 by decide +kernel]
  omega

/-- For u ≥ 1, the cycle limit forces k < unit*u. -/
private theorem grid (hf : finish ≤ Cycles.onceAux) (u k start low : ℕ) (pos : 1 ≤ start) :
    (start ≤ u ∧ low ≤ k) ∧ (reference finish).cycles (unit*u) k < CYCLE_LIMIT ↔
      start ≤ u ∧ low ≤ k ∧ 32768000*u + 1958103205*k < 68550853408 := by
  rw [cycles hf]
  unfold CYCLE_LIMIT unit
  omega

theorem standard_window (hf : finish ≤ Cycles.onceAux) (u k : ℕ) :
    H baseline (1/10^10) (unit*u) k ≤ target ∧
      (reference finish).cycles (unit*u) k < CYCLE_LIMIT ↔
    251 ≤ u ∧ 25 ≤ k ∧ 32768000*u + 1958103205*k < 68550853408 := by
  rw [standard_iff,grid hf _ _ _ _ (by decide)]

theorem improved_window (hf : finish ≤ Cycles.onceAux) (u k : ℕ) :
    H improved (26/10^12) (unit*u) k ≤ target ∧
      (reference finish).cycles (unit*u) k < CYCLE_LIMIT ↔
    172 ≤ u ∧ 21 ≤ k ∧ 32768000*u + 1958103205*k < 68550853408 := by
  rw [retry26_iff,grid hf _ _ _ _ (by decide)]

theorem at_25 (hf : finish ≤ Cycles.onceAux) (k : ℕ) :
    (H baseline (1/10^10) (2^25) k ≤ target ∧
      (reference finish).cycles (2^25) k < CYCLE_LIMIT ↔ 25 ≤ k ∧ k ≤ 30) ∧
    (H improved (26/10^12) (2^25) k ≤ target ∧
      (reference finish).cycles (2^25) k < CYCLE_LIMIT ↔ 21 ≤ k ∧ k ≤ 30) := by
  rw [show (2:ℕ)^25 = unit*256 by rfl,standard_window hf,improved_window hf]
  omega

#print axioms standard_tail
#print axioms improved_tail
#print axioms standard_window
#print axioms improved_window
#print axioms at_25
end Uniform2752.RetryH
