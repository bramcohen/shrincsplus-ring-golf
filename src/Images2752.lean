import KeygenImageChecks
import SignImage2752
import VerifierImage2752

/-! One concrete submission with all three RV64 programs and the 2,752-byte
wire. Admission checks image sizes and buffer layout. It leaves all claims
about execution, correctness and costs to separate theorems. -/

namespace Alias29.U2752
open ShrincsGolf
set_option autoImplicit false

def images2752 : Submission :=
  submission Keygen.Image2752.image Signer.image Verifier.image

theorem images2752_signature : images2752.sizes.signature = 2752 := rfl

private theorem add_sizes (k s v : ℕ)
    (hk : k = 2856) (hs : s = 76240) (hv : v = 114992) :
    k + s + v = 194088 := by rw [hk, hs, hv]

theorem images2752_bytes :
    (images2752.image .keygen).byteSize + (images2752.image .sign).byteSize +
    (images2752.image .verify).byteSize = 194088 :=
  add_sizes (images2752.image .keygen).byteSize (images2752.image .sign).byteSize
    (images2752.image .verify).byteSize Keygen.Image2752.lengths.2.1 Signer.bytes Verifier.facts.1

/-- Close the fixed-layout admission obligation using the three image bounds. -/
theorem images2752_admission : images2752.Admission :=
  (admission_iff _ _ _).mpr
    ⟨Keygen.Image2752.valid.1, Signer.size_lt_limit, Verifier.valid.1⟩

/-- Numerical cycle-limit field for the proposed bound. A proof that every
verification run obeys that bound is a separate obligation. -/
theorem images2752_cycle_limit :
    cycleBound ≤ images2752.sizes.signature * VERIFICATION_CYCLES_PER_BYTE :=
  verification.2.2.2.1

#print axioms images2752_signature
#print axioms images2752_bytes
#print axioms images2752_cycle_limit
#print axioms images2752_admission
end Alias29.U2752
