import Uniform2752MaskAverage
import Uniform2752MaskOwnerWitness

/-! Concrete joint mask law for the 2,752 reader. -/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option linter.constructorNameAsVariable false

/-- `FirstPasses.bounds` on the support of any ν. -/
def toNu {R : Type} (ν : ProbComp R) {D : Finset Query} (L : SecretKey → Layout D)
    (W : R → SecretKey → Witness D) (h : ∀ ρ ∈ support ν, FirstPasses L (W ρ)) :
    ∀ ρ ∈ support ν, Bounds L (W ρ) :=
  fun ρ hρ => (h ρ hρ).bounds

def L2752 (D : Finset Query) : SecretKey → Layout D := fun _ => layoutDeep D

def W2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D)) :
    Alias29.U2754.Images.RawTable → SecretKey → Witness D :=
  fun ρ sk => wfull (layoutDeep D) (Ut ρ sk) (Us ρ sk) (Ub ρ sk) (Uo ρ sk)

def nuBounds2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D))
    (fp : ∀ ρ ∈ support nu, FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ)) :
    NuBounds (L2752 D) (W2752 Ut Us Ub Uo) :=
  toNu nu (L2752 D) (W2752 Ut Us Ub Uo) fp

/-- The key law at the concrete mask. -/
theorem law2752 {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D))
    (fp : ∀ ρ ∈ support nu, FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ)) :
    Short2755.Primary.RootGame.CellChoice.Build.KeyTail.Laws
      (avgKeys nu (Short2755.Primary.RootGame.Alias29.External.Experiment.original D))
      (productFail (L2752 D) (W2752 Ut Us Ub Uo)) :=
  law_installed (L2752 D) (W2752 Ut Us Ub Uo) (nuBounds2752 Ut Us Ub Uo fp)

#print axioms toNu
#print axioms nuBounds2752
#print axioms law2752
end
end Uniform2752.Reuse.Mask
