import Images2752

/-! The submission with the failure-log signer (`SignLogCode2752`). Since the 29 Dec ruling,
`images2752` itself carries this sign image, so `sub` is `images2752` (`sub_eq`). The names
`sub`, `key_same`, `verify_same`, `sizes_same` and `sign_eq` are kept for the modules that
use them. -/

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false

def sub : Submission := submission Keygen.Image2752.image image Verifier.image

theorem sub_eq : sub = images2752 := rfl
theorem key_same : sub.image .keygen = images2752.image .keygen := rfl
theorem verify_same : sub.image .verify = images2752.image .verify := rfl
theorem sizes_same : sub.sizes = images2752.sizes := rfl
theorem sign_eq : sub.image .sign = image := rfl

#print axioms sub_eq
#print axioms key_same
#print axioms verify_same
#print axioms sizes_same
#print axioms sign_eq

end Alias29.U2752.SignerLog
