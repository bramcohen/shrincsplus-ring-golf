import KeygenImageChecks
import SignImage2752
import SignLogCode2752
import VerifierImage2752

/-! One concrete submission with all three RV64 programs and the 2,752-byte
wire. The sign image is the failure-log signer `SignerLog.image` (72,984 bytes,
`SignLogCode2752`; referee ruling of 29 Dec, option (b)). Admission checks image sizes and buffer layout. It leaves all claims
about execution, correctness and costs to separate theorems. -/

namespace Alias29.U2752
open ShrincsGolf
set_option autoImplicit false

def images2752 : Submission :=
  submission Keygen.Image2752.image SignerLog.image Verifier.image

theorem images2752_signature : images2752.sizes.signature = 2752 := rfl

/-- The earlier submission with the 72,816-byte `Signer.image`. Kept for the results about that
image (for instance `Uniform2752ImageLiveInstance`); it differs from `images2752` only in the
sign image. -/
def legacy2752 : Submission :=
  submission Keygen.Image2752.image Signer.image Verifier.image

theorem legacy2752_sign : legacy2752.image .sign = Signer.image := rfl
theorem legacy2752_keygen : legacy2752.image .keygen = images2752.image .keygen := rfl
theorem legacy2752_verify : legacy2752.image .verify = images2752.image .verify := rfl
set_option maxRecDepth 8000 in
theorem legacy2752_sizes : legacy2752.sizes = images2752.sizes := rfl

private theorem add_sizes (k s v : ℕ)
    (hk : k = 2856) (hs : s = 72984) (hv : v = 114992) :
    k + s + v = 190832 := by rw [hk, hs, hv]

theorem images2752_bytes :
    (images2752.image .keygen).byteSize + (images2752.image .sign).byteSize +
    (images2752.image .verify).byteSize = 190832 :=
  add_sizes (images2752.image .keygen).byteSize (images2752.image .sign).byteSize
    (images2752.image .verify).byteSize Keygen.Image2752.lengths.2.1 SignerLog.bytes Verifier.facts.1

/-- Close the fixed-layout admission obligation using the three image bounds. -/
theorem images2752_admission : images2752.Admission :=
  (admission_iff _ _ _).mpr
    ⟨Keygen.Image2752.valid.1, SignerLog.size_lt_limit, Verifier.valid.1⟩

/-- Numerical cycle-limit field for the proposed bound. A proof that every
verification run obeys that bound is a separate obligation. -/
theorem images2752_cycle_limit :
    cycleBound ≤ images2752.sizes.signature * VERIFICATION_CYCLES_PER_BYTE :=
  verification.2.2.2.1

#print axioms images2752_signature
#print axioms legacy2752_sizes
#print axioms images2752_bytes
#print axioms images2752_cycle_limit
#print axioms images2752_admission
#print axioms legacy2752_sign
#print axioms legacy2752_keygen
#print axioms legacy2752_verify
#print axioms legacy2752_sizes
end Alias29.U2752
