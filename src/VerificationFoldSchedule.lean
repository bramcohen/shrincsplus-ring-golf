import Uniform2752ScreenCensus
namespace Alias29.U2752.VerifyChains.Fold
open Uniform2752.CountScreen (layer)
open Uniform2753.CountScreen (Row)
set_option autoImplicit false
theorem shape : ∀ l : Fin 4, let r := layer l.val
 (r.plain = 12 ∨ r.plain = 13) ∧ (r.pairs = 6 ∨ r.pairs = 7) ∧
  (r.width = 43 ∨ r.width = 54) := by decide +kernel
#print axioms shape
end Alias29.U2752.VerifyChains.Fold
