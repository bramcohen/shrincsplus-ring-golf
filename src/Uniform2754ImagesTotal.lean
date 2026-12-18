import Uniform2754ImagesCount
namespace Alias29.U2754.Images.Bank
open Uniform2754.Calls Uniform2754.Calls.Fixed
open Uniform2754.Calls.Hypertree (TopTable Path topCalls)
open Alias29.U2754.Digest (Answer)
open Finset BigOperators ShrincsGolfCandidate.Match
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000
variable (seed : BitVec 128) (build : Context → TopTable → Setup) (fallback : Context → Path)
    (n : ℕ)

def cost (e : Context) (w : Exposed) (f : Fin n → Answer) : ℕ :=
  topCalls w.2.1 + 1 + calls
    (maskedPolicy (policy seed build fallback e) (fallback e) w.2.1)
    n f 0 (start e w.2.1) (w.1,w.2.2)

theorem cost_eq (e : Context) (w : Exposed) :
    (𝔼 f,R ^ cost seed build fallback n e w f) =
      amount (policy seed build fallback) fallback n start e w := by
  simp only [cost,amount,pow_add,pow_one,← mul_expect,count_law]

theorem total (seed : BitVec 128) :
    (𝔼 x,𝔼 f,R ^ cost seed build fallback n (context x) (fields seed x) f) < (2:ℝ)^16 := by
  refine lt_of_eq_of_lt ?_ (gates_bound seed build fallback n)
  exact expect_congr rfl (fun x _ => cost_eq seed build fallback n (context x) (fields seed x))

#print axioms total
end
end Alias29.U2754.Images.Bank
