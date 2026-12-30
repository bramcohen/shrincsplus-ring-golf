import Images2752

/-! The original signer for loaded-data and execution proofs. See
docs/reduction/LegacyImages2752.md. -/
namespace Alias29.U2752
open ShrincsGolf
set_option autoImplicit false

/-- Original 72,816-byte signer used by the loaded-data and path proofs. -/
def legacy2752 : Submission :=
  submission Keygen.Image2752.image Signer.image Verifier.image

theorem legacy2752_sign : legacy2752.image .sign = Signer.image := rfl
theorem legacy2752_keygen : legacy2752.image .keygen = images2752.image .keygen := rfl
theorem legacy2752_verify : legacy2752.image .verify = images2752.image .verify := rfl
set_option maxRecDepth 8000 in
theorem legacy2752_sizes : legacy2752.sizes = images2752.sizes := rfl

#print axioms legacy2752_sign
#print axioms legacy2752_keygen
#print axioms legacy2752_verify
#print axioms legacy2752_sizes
end Alias29.U2752
