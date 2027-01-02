import Uniform2754ChainScalarProofProject
import Uniform2754ChainScalarProofSpectrum
import Uniform2754ChainScalarProofSample
import Uniform2754ChainScalarProofExchange
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical

theorem coneAt (k j i : ℕ) : Cone (massAt k j i) := by
  unfold massAt
  refine Cone.sum _ (fun u m => ∑ v ∈ range (j+1), if u+v=i then samples k j u v m else 0) ?_
  intro u _
  refine Cone.sum _ (fun v m => if u+v=i then samples k j u v m else 0) ?_
  intro v _
  by_cases h : u+v=i
  · simp only [h,if_true]
    exact Cone.sum _ (fun x m => sample4 9 (testRank 9 x m) k j u v)
      (fun x _ => sampleCone ..)
  simp only [h,if_false]
  exact Cone.const 0

def census (k j i : ℕ) := Classical.choose (resolve (coneAt k j i))
theorem censusEq (k j i : ℕ) : resolution (massAt k j i) (census k j i) :=
  Classical.choose_spec (resolve (coneAt k j i))

def direct : Rows := fun k j i d => (census k j i d : ℚ) / priceDen4 (k+j)
theorem directGood : Good direct := by
  intro k j i d
  unfold direct priceDen4
  positivity

theorem directRealizes : Realizes direct := by
  intro b hb k j f
  rw [sameSigned b hb,signedMass,wordEval,sum_div]
  apply sum_congr rfl
  intro i _
  rw [censusEq k j i (f i),sum_div]
  apply sum_congr rfl
  intro d _
  rw [direct,div_mul_eq_mul_div]
#print axioms directRealizes
end
end Uniform2754.ChainScalarProof
