import Alias29ColumnSaltSwap
import Alias29ColumnHiddenSeed
namespace Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 65000
set_option maxRecDepth 580
section
open ShrincsGolf
open _root_.Alias29.Images
open scoped Classical
theorem replace_back (sk : SecretKey) (p : Private) :
    replaceLow (replaceLow sk p) (low sk) = sk := by
  apply BitVec.eq_of_toNat_eq
  rw [replace_nat,replace_nat,low,BitVec.toNat_ofNat]
  exact undo sk.toNat p.isLt
def exchange : (SecretKey × Private) ≃ (SecretKey × Private) :=
  let f := fun p : SecretKey × Private => (replaceLow p.1 p.2,low p.1)
  have e : Function.Involutive f := by
    intro p
    simp only [f,replace_back,low_new]
  ⟨f,f,e,e⟩

#print axioms exchange
#print axioms high_new
end

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images
open scoped ENNReal Classical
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
