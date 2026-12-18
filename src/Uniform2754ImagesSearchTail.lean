import Uniform2754ImagesSearchTotal
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Uniform2754.Calls.Hypertree (topCalls)
open Alias29.Images.Tree (seed128)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
theorem readTail (sk : SecretKey) (m : Message) :
    let p := 𝔼 c, if Alias29.Cycles.cutoff < readCount sk m c then (1:ℝ) else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 := by
  apply Alias29.Signing.cutoff_markov
  rw [expect_mul]
  refine le_trans ?_ (readMoment sk m).le
  apply expect_le_expect
  intro c _
  split
  next h => rw [one_mul]; exact pow_le_pow_right₀ rate_one h.le
  rw [zero_mul]
  exact pow_nonneg (zero_le_one.trans rate_one) _
#print axioms readTail
end
end Alias29.U2754.Images.Bank
