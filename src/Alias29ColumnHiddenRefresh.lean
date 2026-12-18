import Alias29ColumnSaltSwap
import Alias29ColumnHiddenInvolution
namespace Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 65000
set_option maxRecDepth 580
set_option exponentiation.threshold 10000
theorem freshKey {C : Type} (f : SecretKey → ProbComp C) :
    𝒮[($ᵗ SecretKey) >>= f] =
    𝒮[($ᵗ SecretKey) >>= fun sk => ($ᵗ Private) >>= fun p => f (replaceLow sk p)] := by
  refine Eq.trans ?_ (uniformPerm exchange (fun z => f z.1)).symm
  apply evalSPMF_bind_congr'
  intro sk
  exact (ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
#print axioms freshKey
end
end Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
