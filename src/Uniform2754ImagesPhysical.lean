import Uniform2754ImagesDomain
import Uniform2754ImagesJoined
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (Policy Path TopTable State topCalls)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 35000
variable {H : Type} (d : RawTable → Policy H owner) (defaults : RawTable → Path)
    (n : ℕ) (initial : RawTable → TopTable → State H)

theorem physicalSigner (seed : BitVec 128) :
    (𝔼 x, actualCharge d defaults n initial (physicalRun seed x)) < (2:ℝ)^16 := by
  refine lt_of_eq_of_lt (physical_law seed (actualCharge d defaults n initial)) ?_
  rw [ex_prod]
  have cover : ∀ a,request seed a ∈ book := fun _ => included rfl
  have reads : ∀ k : Used, physicalQuery k.val ∈ book := fun _ => included rfl
  refine lt_of_eq_of_lt ?_ (signer_law d defaults n initial seed book cover reads)
  refine Eq.trans ?_ (full_law seed book cover reads
    (fun e => charge d defaults n initial e.1 e.2)).symm
  exact expect_congr rfl (fun e _ => integrate d defaults n initial e)

#print axioms physicalSigner
end
end Alias29.U2754.Images.Bank
