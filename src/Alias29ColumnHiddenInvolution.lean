import Alias29ColumnHiddenSeed
namespace Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
open ShrincsGolf
open _root_.Alias29.Images
open scoped Classical
noncomputable section
set_option maxHeartbeats 65000
set_option maxRecDepth 580
set_option exponentiation.threshold 10000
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
end Short2755.Primary.RootGame.Alias29.External.Projection.Hidden
