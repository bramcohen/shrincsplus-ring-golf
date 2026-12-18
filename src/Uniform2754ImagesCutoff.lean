import Uniform2754ImagesSingle
import Alias29Retry
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Uniform2754.Calls.Hypertree (TopTable Path)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
variable (sk : SecretKey) (m : Message) (n : ℕ) (hn : n ≤ 2^64)
    (seed : BitVec 128) (build : Context → TopTable → Setup) (fallback : Context → Path)

theorem cutoff :
    let p := 𝔼 c, if Alias29.Cycles.cutoff < singleCount sk m n hn seed build fallback c
      then (1:ℝ) else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 := by
  apply Alias29.Signing.cutoff_markov
  rw [expect_mul]
  refine le_trans ?_ (oneTable sk m n hn seed build fallback).le
  apply expect_le_expect
  intro c _
  split
  next h => rw [one_mul]; exact pow_le_pow_right₀ rate_one h.le
  rw [zero_mul]
  exact pow_nonneg (zero_le_one.trans rate_one) _

theorem dominated (measured : Context → ℕ)
    (bound : ∀ c,measured c ≤ singleCount sk m n hn seed build fallback c) :
    (𝔼 c,R ^ measured c) < (2:ℝ)^16 :=
  lt_of_le_of_lt (ex_le_ex (fun c => pow_le_pow_right₀ rate_one (bound c)))
    (oneTable sk m n hn seed build fallback)
#print axioms cutoff
#print axioms dominated
end
end Alias29.U2754.Images.Bank
