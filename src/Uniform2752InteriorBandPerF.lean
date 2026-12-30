import Uniform2752InteriorBandPerRuntime
import Uniform2752InteriorBandReuse

/-! Slot equality using the transport theorem. See InteriorRuntimeSplit2752.md. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

open Uniform2752InteriorBandTransportCheck

theorem perF_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (D : Descriptor) (sel : List (List Nat)) (t : Nat)
    (hn : I.tables false = FN) (hD : D = descOf I) :
    perF K P I D sel t = per K P I (sel.take t) t := by
  rw [perF,perFT_eq K P I D _ sel t hD,perT_eq K P I sel t hn]

#print axioms perF_eq
end Uniform2752InteriorBandRates
