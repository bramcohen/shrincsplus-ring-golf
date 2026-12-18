import Uniform2754ImagesKeptBound
import Uniform2754ImagesSearchTail
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

open Uniform2754.Calls
open Uniform2754.Calls.Hypertree (State)
open Alias29.U2754.Digest (Answer Place)
open Uniform2754.Calls.Digest (Stage Mark pick blocked)
open scoped Classical
attribute [local irreducible] Bank.book
set_option synthInstance.maxSize 35000

open Alias29.Shortage
open Finset BigOperators ShrincsGolfCandidate.Match
theorem tape_eq (c : Bank.Context) : tape (Alias29.Shortage.Final.table c) = c := by
  funext q
  exact Alias29.Shortage.Final.on_table c _ q.property
variable {M : Type} (z : Body M) (sk : SecretKey) (m : Message)
def paid (c : Bank.Context) := calls (Alias29.Shortage.Final.table c)
   (programs (engine z) .sign (sk,m))
theorem paid_moment (r : ∀ c : Bank.Context, Ready z sk (Alias29.Shortage.Final.table c)) :
    (𝔼 c, R ^ paid z sk m c) < (2:ℝ)^16 := by
  refine lt_of_le_of_lt ?_ (Bank.readMoment sk m)
  apply expect_le_expect
  intro c _
  apply pow_le_pow_right₀ rate_one
  have b := sign_bound z sk m _ (r c)
  rw [tape_eq] at b
  exact b
theorem paid_tail (r : ∀ c : Bank.Context, Ready z sk (Alias29.Shortage.Final.table c)) :
    let p := 𝔼 c, if Alias29.Cycles.cutoff < paid z sk m c then (1:ℝ) else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 := by
  apply Alias29.Signing.cutoff_markov
  rw [expect_mul]
  refine le_trans ?_ (paid_moment z sk m r).le
  apply expect_le_expect
  intro c _
  split
  next h => rw [one_mul]; exact pow_le_pow_right₀ rate_one h.le
  rw [zero_mul]
  exact pow_nonneg (zero_le_one.trans rate_one) _
#print axioms paid_tail

end
end Alias29.U2754.Images.Kept

