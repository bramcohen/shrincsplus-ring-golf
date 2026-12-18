import Uniform2754ImagesStream
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Uniform2754.Calls.Hypertree (TopTable Path)
open Alias29.U2754.Digest (Answer)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600
variable (sk : SecretKey) (m : Message) (n : ℕ) (hn : n ≤ 2^64)

theorem independent (F : Context → (Fin n → Answer) → ℝ) :
    (𝔼 x,F (prior (context x)) (answers sk m n hn (context x))) =
    𝔼 x,𝔼 f,F (prior (context x)) f := by
  refine Eq.trans (refill_law (fun x => F (prior (context x))
    (answers sk m n hn (context x)))).symm ?_
  rw [ex_prod]
  apply expect_congr rfl
  intro x _
  refine Eq.trans ?_ (answers_refill sk m n hn x (F (prior (context x))))
  apply expect_congr rfl
  intro z _
  rw [prior_eq]

variable (seed : BitVec 128) (build : Context → TopTable → Setup) (fallback : Context → Path)

def actual (x : Input book) :=
  cost seed build fallback n (prior (context x)) (fields seed x) (answers sk m n hn (context x))

theorem integrated :
    (𝔼 x,R ^ actual sk m n hn seed build fallback x) =
    𝔼 x, 𝔼 w, amount (policy seed build fallback) fallback n start (prior (context x)) w := by
  refine Eq.trans (average seed (fun e w =>
    R ^ cost seed build fallback n (prior e) w (answers sk m n hn e))) ?_
  refine Eq.trans (independent sk m n hn (fun e f =>
    𝔼 w,R ^ cost seed build fallback n e w f)) ?_
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
  exact expect_congr rfl (fun w _ => cost_eq seed build fallback n _ w)
#print axioms integrated
end
end Alias29.U2754.Images.Bank
