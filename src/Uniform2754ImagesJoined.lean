import Uniform2754ImagesSample
import Uniform2754ImagesSigner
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

def actualCharge (y : Early × Tapes) : ℝ :=
  R ^ topCalls y.2.1 * R * fixedRun (maskedPolicy (d y.1.1) (defaults y.1.1) y.2.1)
    n 0 (initial y.1.1 y.2.1) (y.1.2,y.2.2)

theorem integrate (e : Early) :
    (𝔼 t, actualCharge d defaults n initial (e,t)) = charge d defaults n initial e.1 e.2 := by
  rw [ex_prod]
  unfold charge
  apply expect_congr rfl
  intro o _
  rw [mul_expect]
  rfl

theorem joined (D : Finset Query) (v : Early → Tips)
    (covered : ∀ e j,(rows (v e)).ask j ∈ D)
    (seed : BitVec 128) (cover : ∀ a,request seed a ∈ D)
    (reads : ∀ k : Used, physicalQuery k.val ∈ D) :
    (𝔼 x, actualCharge d defaults n initial (observe D v covered seed cover reads x)) <
      (2:ℝ)^16 := by
  refine lt_of_eq_of_lt (observe_law D v covered seed cover reads
    (actualCharge d defaults n initial)) ?_
  rw [ex_prod]
  refine lt_of_eq_of_lt ?_ (signer_law d defaults n initial seed D cover reads)
  refine Eq.trans ?_ (full_law seed D cover reads
    (fun e => charge d defaults n initial e.1 e.2)).symm
  exact expect_congr rfl (fun e _ => integrate d defaults n initial e)

#print axioms joined
end
end Alias29.U2754.Images.Bank
