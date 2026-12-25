import ShrincsGolf.Parameters
namespace Alias29.U2754.Images.Candidate
open ShrincsGolf
set_option autoImplicit false

/-- The signature size of the 2,752-byte candidate. -/
def size : Sizes := ⟨2752⟩

/-- Admission of the size alone (`S ≤ 2^14`), by `decide`; the pattern of `Kept.legal`. -/
theorem legal : size.Valid := by decide +kernel

/-- The same for any signature size, so that later statements can take the size as a
parameter: every size up to `2^14` is valid. -/
theorem valid_of_le (S : ℕ) (h : S ≤ MAX_SIGNATURE_BYTES) : (⟨S⟩ : Sizes).Valid := h

theorem legal_of_le : size.signature ≤ MAX_SIGNATURE_BYTES := legal

end Alias29.U2754.Images.Candidate
