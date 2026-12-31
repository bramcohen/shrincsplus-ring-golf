import VerificationStages
namespace Alias29.U2752.VerifyChains
open ShrincsGolf.Riscv VerifyStages
set_option autoImplicit false
variable {image : Image} {A B : Boundary} {n : Nat}
structure Charges where
 enter : Nat
 step : Nat
 leave : Nat
variable {c : Charges}
end Alias29.U2752.VerifyChains
