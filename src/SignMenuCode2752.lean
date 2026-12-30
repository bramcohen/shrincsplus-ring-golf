import Alias29StartBase
import SignImage2752

/-! The signer menu occupies code words 5994-6247 (0x6da8 to 0x71a0).
Any image holding these words runs the menu exactly as the signer does. -/

namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

/-- The signer's 254 menu words, from 0x6da8. -/
def menuWords : List (BitVec 32) := (image.code.drop 5994).take 254

/-- An image whose code holds the signer menu at 0x6da8. -/
class MenuCode (im : Image) : Prop where
  code : CodeAt im 0x6da8 menuWords

set_option maxRecDepth 20000 in
/-- Undetermined images default to the signer's, so existing call sites stay unchanged. -/
@[default_instance] instance signerMenu : MenuCode image := ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

set_option maxRecDepth 20000 in
theorem menuWords_length : menuWords.length = 254 := by decide

/-- A piece of the menu, k words in. -/
theorem MenuCode.piece {im : Image} [h : MenuCode im] (k : Nat) (xs : List (BitVec 32))
    (p : Word) (at_ : p = 0x6da8#64 + BitVec.ofNat 64 (4*k))
    (fits : k + xs.length ≤ 254) (eq : (menuWords.drop k).take xs.length = xs) :
    CodeAt im p xs := by
  have := CodeAt.sub h.code k xs.length (by rw [menuWords_length]; exact fits)
  rw [eq] at this
  rw [at_]; exact this

end Alias29.U2752.Signer
