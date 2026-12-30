import Uniform2752InteriorBandFinishRuntime
import Uniform2752InteriorBandForward

/-! Direct forward rates. See InteriorRuntimeSplit2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def ratesF (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) :=
  let A := forward K P I D
  finishFT K I A.tables A.state.sel A.state.charges

end Uniform2752InteriorBandRates
