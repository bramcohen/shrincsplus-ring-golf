import Uniform2754ImagesCounter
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

private theorem below_all {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ)
    {b : ℝ} (hb : ∀ x, f x < b) : (𝔼 x, f x) < b := by
  obtain ⟨r,_,h⟩ := exists_max_image univ f univ_nonempty
  calc
    _ ≤ 𝔼 _ : A, f r := ex_le_ex (fun y => h y (mem_univ y))
    _ = f r := by rw [Fintype.expect_const]
    _ < b := hb r

variable (seed : BitVec 128) (build : Context → TopTable → Setup) (fallback : Context → Path)

theorem streamBound :
    (𝔼 x,R ^ actual sk m n hn seed build fallback x) < (2:ℝ)^16 := by
  rw [integrated]
  exact below_all _ (fun x => point (policy seed build fallback) fallback n start
    (prior (context x)))
#print axioms streamBound
end
end Alias29.U2754.Images.Bank
