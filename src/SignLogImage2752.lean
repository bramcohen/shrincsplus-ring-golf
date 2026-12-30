import Images2752
import SignLogCode2752

/-! The submission with the failure-log signer (`SignLogCode2752`): `images2752` with only the
sign image replaced. `key_same`, `verify_same`, `sizes_same` and `sign_eq` relate the two. -/

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false

def sub : Submission := submission Keygen.Image2752.image image Verifier.image

theorem key_same : sub.image .keygen = images2752.image .keygen := rfl
theorem verify_same : sub.image .verify = images2752.image .verify := rfl
set_option maxRecDepth 8000 in
theorem sizes_same : sub.sizes = images2752.sizes := rfl
theorem sign_eq : sub.image .sign = image := rfl

#print axioms key_same
#print axioms verify_same
#print axioms sizes_same
#print axioms sign_eq

end Alias29.U2752.SignerLog
