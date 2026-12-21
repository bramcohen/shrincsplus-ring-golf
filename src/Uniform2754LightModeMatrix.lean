import Uniform2754LightMode
import Uniform2754ChainRadiusProofJointShiftModeKernel
import Uniform2754ChainRadiusProofJointShiftAxes
import Uniform2754ChainRadiusProofJointShiftHybridWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

/-- UNTESTED.  The heavy matrix generator is the light one. -/
theorem modeQuote_light (u b : ℕ) (n : Bool → ℕ) (R T L : ℕ) (i seen a c r out : Bool) (tag : ℕ) :
    modeQuote u b n R T L i seen a c r out tag =
      _root_.Uniform2754.LightMode.modeQuoteN u b n R T L i seen a c r out tag := rfl

theorem modeMatrix_light (u b e l R T L : ℕ) (i seen out : Bool) (tag : ℕ) :
    modeMatrix u b e l R T L i seen out tag =
      _root_.Uniform2754.LightMode.modeMatrixN u b e l R T L i seen out tag := rfl

theorem modeClass_light (e l R T L : ℕ) (i seen out : Bool) (tag : Fin 4) (a : Fin 6) :
    modeClass e l R T L i seen out tag a =
      _root_.Uniform2754.LightMode.modeMatrixN (widthAt a) (blockAt a) e l R T L i seen out tag.val := rfl

#print axioms modeClass_light
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
